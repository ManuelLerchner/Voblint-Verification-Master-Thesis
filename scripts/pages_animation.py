#!/usr/bin/env python3
"""Run Voblint on the animation's program and write what it reports to pages/animation-data.js."""

import json
import re
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PROGRAM = "pages/data/animation/count.vimp"
SPLIT = "entry-state"

# The animation's name for each copy of a function: which call it belongs to.
COPIES = {
    "main / root context": "main",
    "count / [2,2]": "two",
    "count / [1,1]": "one",
}


def voblint(context, *flags):
    command = [str(REPO / "cli/voblint"), "--analysis", "interval"]
    command += ["--context", context, *flags, PROGRAM]
    return subprocess.run(command, cwd=REPO, capture_output=True, text=True, check=True)


def snapshot(context):
    """Program points with their states, and the labelled edges between them."""
    nodes, edges, owner = {}, [], {}
    section = cluster = node = None
    for line in voblint(context, "--graph-snapshot").stdout.splitlines():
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
            node["dead"] = "[unreachable]" in line
        elif section == "nodes" and (m := re.match(r"^\s+(\w+)=(.+)$", line)):
            node["state"][m[1]] = m[2]
        elif section == "edges" and (m := re.match(r"^  (\w+) -> (\w+): (.*)$", line)):
            edges.append(m.groups())
    return nodes, edges


def verdicts(context):
    rows = re.findall(
        r"^\d+:\d+\s+(\S+)\s+(.+?)\s{2,}(PROVED|REFUTED|UNKNOWN|DEAD)\s+(.*)$",
        voblint(context).stdout,
        re.M,
    )
    return [
        dict(zip(("point", "condition", "verdict", "state"), r, strict=True))
        for r in rows
    ]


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
    steps = solver_steps()
    for target, right in parts.items():
        reads = {source for part in right for source in part["from"]}
        asked = {s["ask"] for s in steps if "ask" in s and s["from"] == target}
        if reads != asked:
            raise SystemExit(
                f"{target}: the graph reads {reads}, the solver asked {asked}"
            )
    data = {
        "source": (REPO / PROGRAM).read_text().rstrip().splitlines(),
        "merged": {"nodes": merged, "checks": verdicts("none")},
        "split": {"nodes": split, "checks": verdicts(SPLIT)},
        "equations": parts,
        "seeds": seeds,
        "solve": steps,
    }
    body = json.dumps(data, indent=1, ensure_ascii=False)
    (REPO / "pages/animation-data.js").write_text(
        f"// Generated by scripts/pages_animation.py from Voblint's own output. Do not edit.\nglobalThis.FILM = {body};\n"
    )


if __name__ == "__main__":
    main()
