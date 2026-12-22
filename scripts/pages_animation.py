#!/usr/bin/env python3
"""Run Voblint on the animation's program and write what it reports to pages/animation-data.js."""

import json
import re
import subprocess
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PROGRAM = "pages/data/animation/count.vimp"
# The same program with two divisions, for the last scene.
DIVIDE = "pages/data/animation/divide.vimp"
SPLIT = "entry-state"
# The expressions of that program whose values the last scene shows, by line.
SHOWN = {
    2: ["0"],
    4: ["i + 1"],
    6: ["i"],
    10: ["count(2)"],
    11: ["count(1)"],
    12: ["a"],
    13: ["b"],
    14: ["b"],
    15: ["a - 2"],
}

# The animation's name for each copy of a function: which call it belongs to.
COPIES = {
    "main / root context": "main",
    "count / [2,2]": "two",
    "count / [1,1]": "one",
}


def voblint(context, *flags, program=PROGRAM):
    command = [str(REPO / "cli/voblint"), "--analysis", "interval"]
    command += ["--context", context, *flags, str(program)]
    return subprocess.run(command, cwd=REPO, capture_output=True, text=True, check=True)


def snapshot(context, program=PROGRAM):
    """Program points with their states, and the labelled edges between them.

    Points that Voblint reports as unreachable are left out.
    """
    nodes, edges, owner, dead = {}, [], {}, set()
    section = cluster = node = None
    for line in voblint(
        context, "--graph-snapshot", program=program
    ).stdout.splitlines():
        if re.match(r"^\w+:$", line):
            section = line[:-1]
        elif section == "clusters" and (m := re.match(r"^  \w+: (.*)$", line)):
            cluster = m[1]
        elif section == "clusters" and line.strip():
            owner[line.strip()] = cluster
        elif section == "nodes" and (m := re.match(r"^  (\w+): (\S+)", line)):
            node = nodes.setdefault(
                m[1], {"point": m[2], "context": owner[m[1]], "state": {}}
            )
            if "[unreachable]" in line:
                dead.add(m[1])
        elif section == "nodes" and (m := re.match(r"^\s+(\w+)=(.+)$", line)):
            node["state"][m[1]] = m[2]
        elif section == "edges" and (m := re.match(r"^  (\w+) -> (\w+): (.*)$", line)):
            edges.append(m.groups())
    live = {n: v for n, v in nodes.items() if n not in dead}
    return live, [e for e in edges if e[0] in live and e[1] in live]


def source(program):
    return (REPO / program).read_text().rstrip().splitlines()


def verdicts(context, program=PROGRAM):
    rows = re.findall(
        r"^\d+:\d+\s+(\S+)\s+(.+?)\s{2,}(PROVED|REFUTED|UNKNOWN|DEAD)\s+(.*)$",
        voblint(context, program=program).stdout,
        re.M,
    )
    return [
        dict(zip(("point", "condition", "verdict", "state"), r, strict=True))
        for r in rows
    ]


def divisions(context):
    """What Voblint says about the divisions, by source line."""
    rows = re.findall(
        r"^(\d+):\d+\s+\S+\s+(ERROR|WARNING)\s+(.*division by zero.*)$",
        voblint(context, program=DIVIDE).stdout,
        re.M,
    )
    return {int(line): {"severity": s, "message": m} for line, s, m in rows}


def expression_values():
    """The value of each shown expression, for each copy of its function.

    A fresh variable takes the expression's value just before its line, and
    Voblint reports that variable. Extra variables do not change the others.
    """
    lines, probes = [], {}
    for number, line in enumerate(source(DIVIDE), 1):
        for expression in SHOWN.get(number, []):
            probe = f"probe{len(probes)}"
            probes[probe] = {"line": number, "expression": expression, "values": {}}
            lines.append(f"{probe} = {expression};")
        lines.append(line)
    with tempfile.TemporaryDirectory() as folder:
        program = Path(folder) / "probes.vimp"
        program.write_text("\n".join(lines) + "\n")
        nodes, edges = snapshot(SPLIT, program)
    for _, target, action in edges:
        if m := re.match(r"(?:combine )?(probe\d+) := ", action):
            node = nodes[target]
            probes[m[1]]["values"][COPIES[node["context"]]] = node["state"][m[1]]
    # The parameter and the loop test are read where the graph evaluates them.
    split, _ = snapshot(SPLIT)
    for line, name, point in [(1, "n", "entry_count"), (3, "i", "pp1")]:
        probes[f"{name}{line}"] = {
            "line": line,
            "expression": name,
            "values": {
                COPIES[v["context"]]: v["state"][name]
                for v in split.values()
                if v["point"] == point
            },
        }
    if missing := [p for p in probes.values() if not p["values"]]:
        raise SystemExit(f"no value for {missing}")
    return sorted(probes.values(), key=lambda p: p["line"])


def equations(nodes, edges):
    """One equation per point and context: the edges that lead there.

    A call enters a function through a seed, which the point after the call
    fills in when it is solved.
    """
    key = {n: f"{COPIES[v['context']]}/{v['point']}" for n, v in nodes.items()}
    parts = {k: [] for k in key.values()}
    seeds = {}
    for source, target, action in edges:
        if action.startswith("enter "):
            seeds[key[target].split("/")[0]] = {"act": action, "from": [key[source]]}
        elif action.startswith("combine "):
            before = next(
                s for s, t, a in edges if t == target and a.startswith("call-to-return")
            )
            parts[key[target]].append(
                {
                    "act": action.removeprefix("combine "),
                    "from": [key[before], key[source]],
                }
            )
        elif not action.startswith("call-to-return"):
            parts[key[target]].append({"act": action, "from": [key[source]]})
    return parts, seeds


def solver_steps():
    """The solver's questions, seeds and updates, in the order it made them.

    Each step carries the changes of the stable set that follow from it.
    """
    trace = voblint(SPLIT, "--trace", "--format", "jsonl").stderr
    events = [json.loads(line) for line in trace.splitlines() if line.startswith("{")]
    copies = {"[2,2]": "two", "[1,1]": "one"}

    def key(u):
        copy = copies[u["context"]["values"][0]] if u["context"]["values"] else "main"
        return f"{copy}/{u.get('node') or 'seed'}"

    def state(value):
        return dict(re.findall(r"([#\w]+)=(⊤|\[[^\]]*\])", value))

    steps, answer, operator = [], None, False
    for e in events:
        kind = e["event"]
        if kind == "query_local":
            steps.append({"ask": key(e["target"]), "from": key(e["current"])})
        elif kind == "side":
            steps.append(
                {
                    "seed": key(e["target"]).split("/")[0],
                    "from": key(e["current"]),
                    "value": state(e["value"]),
                }
            )
        elif kind == "answer":
            answer, operator = state(e["value"]), False
            if not answer:
                steps.append({"set": key(e["current"]), "value": None})
            steps[-1].setdefault("done", []).append(key(e["current"]))
        elif kind == "widen":
            operator = True
        elif kind == "update_local":
            steps[-1]["done"].remove(key(e["unknown"]))
            steps.append({"set": key(e["unknown"]), "value": state(e["new"])})
            if operator:
                steps[-1]["answer"] = answer
            steps[-1]["done"] = [key(e["unknown"])]
        elif kind in ("eq", "stable_add", "stable_remove", "wpoint_add") and steps:
            u = e["unknown"]
            if "node" in u:
                steps[-1].setdefault(kind, []).append(key(u))
    return steps


def main():
    merged, _ = snapshot("none")
    split, edges = snapshot(SPLIT)
    parts, seeds = equations(split, edges)
    steps = [
        s
        for s in solver_steps()
        if s.get("ask", s.get("set", "/seed")) in {*parts, "/seed"}
    ]
    if source(DIVIDE)[: len(source(PROGRAM)) - 1] != source(PROGRAM)[:-1]:
        raise SystemExit(f"{DIVIDE} must extend {PROGRAM}")
    for target, right in parts.items():
        reads = {source for part in right for source in part["from"]}
        asked = {s["ask"] for s in steps if "ask" in s and s["from"] == target}
        if reads != asked:
            raise SystemExit(
                f"{target}: the graph reads {reads}, the solver asked {asked}"
            )
    data = {
        "source": source(PROGRAM),
        "merged": {"nodes": merged, "checks": verdicts("none")},
        "split": {"nodes": split, "checks": verdicts(SPLIT)},
        "equations": parts,
        "seeds": seeds,
        "solve": steps,
        "divide": {
            "source": source(DIVIDE),
            "checks": verdicts(SPLIT, DIVIDE),
            "split": divisions(SPLIT),
            "merged": divisions("none"),
            "values": expression_values(),
        },
    }
    body = json.dumps(data, indent=1, ensure_ascii=False)
    (REPO / "pages/animation-data.js").write_text(
        f"// Generated by scripts/pages_animation.py from Voblint's own output. Do not edit.\nglobalThis.FILM = {body};\n"
    )


if __name__ == "__main__":
    main()
