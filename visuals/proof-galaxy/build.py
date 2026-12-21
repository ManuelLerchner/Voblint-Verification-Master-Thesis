#!/usr/bin/env python3
"""Turn the exported proof dependencies into the galaxy's data.js.

Reads build/proof-galaxy/raw.json (see export.sh). Isabelle-internal facts are
followed through: if a proof uses an internal fact, the edge goes to the named
facts that one uses. A star is a fact a user can refer to by name.
"""

import json
import math
import random
from collections import Counter, defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ROOT = "Analysis_Certified.run_voblint_source_sound"

# Label, colour, sessions. The order is the walk around the galaxy.
GROUPS = [
    ("Source language and graph", "#6fb7ff", ["VIMP", "CFG", "Compile"]),
    ("Top-down solver (prior work)", "#ffd34d", ["TD"]),
    (
        "Solver bridge and framework",
        "#ff8a4c",
        ["Solver", "Framework", "Routing", "Exec"],
    ),
    ("Abstract domains", "#7be0b0", ["Domain", "Nonrelational"]),
    (
        "Analyses",
        "#ff6f91",
        [
            f"Analysis_{a}"
            for a in ("Sign", "Interval", "Parity", "Congruence", "Int", "Relational")
        ],
    ),
    ("Results and run_voblint", "#ffffff", ["Result", "CLI", "Codegen"]),
    ("Examples and regressions", "#8b94a7", ["Examples"]),
]

LANDMARKS = [
    (ROOT, "The end-to-end theorem"),
    (
        "Analysis_Certified.run_voblint_check_sound",
        "Every reached check is reported soundly",
    ),
    ("Analysis_Certified.run_voblint_dead_check_unreached", "DEAD means unreachable"),
    ("Simulation_Preservation.csim_step", "The graph simulates the source"),
    ("Activation_Backbone.activation_collect_sound", "A cover contains every trace"),
    (
        "TD_side_upd_rule.TD_side_upd_rule.partial_post_solution",
        "The solver's certificate",
    ),
    (
        "Congruence_Arithmetic.congruence_mod_sound",
        "The remainder rule Goblint got wrong",
    ),
]


def group_of(session):
    name = session.removeprefix("Voblint_")
    for i, (_, _, sessions) in enumerate(GROUPS):
        if name in sessions or (name.startswith("Examples") and "Examples" in sessions):
            return i
    raise SystemExit(f"build.py: session {session} belongs to no group")


def named_deps(raw):
    """Direct dependencies with internal facts replaced by what they use."""
    result, missing = {}, set()
    for name, fact in raw.items():
        if fact["internal"]:
            continue
        deps, seen, queue = set(), set(), list(fact["deps"])
        while queue:
            dep = queue.pop()
            if dep in seen:
                continue
            seen.add(dep)
            if dep not in raw:
                missing.add(dep)
            elif raw[dep]["internal"]:
                queue.extend(raw[dep]["deps"])
            elif dep != name:
                deps.add(dep)
        result[name] = deps
    return result, missing


def cone(deps, start):
    depth, queue = {start: 0}, deque([start])
    while queue:
        name = queue.popleft()
        for dep in deps[name]:
            if dep not in depth:
                depth[dep] = depth[name] + 1
                queue.append(dep)
    return depth


def place(names, raw, depth):
    """A flat spiral: the root in the centre, its proof around it by depth.

    Each group of sessions owns an arm and each theory a clump along it.
    Facts the root does not use sit further out on the same arm.
    """
    rng = random.Random(7)
    deepest = max(depth.values())
    theories = defaultdict(list)
    for name in names:
        theories[name.split(".")[0]].append(name)
    offset = {t: (rng.gauss(0, 0.17), rng.gauss(0, 1)) for t in sorted(theories)}
    positions = {}
    for name in names:
        if name == ROOT:
            positions[name] = (0.0, 0.0, 0.0)
            continue
        group = group_of(raw[name]["session"])
        turn, lift = offset[name.split(".")[0]]
        if name in depth:
            radius = 9 + 62 * (depth[name] / deepest) ** 0.8 + rng.gauss(0, 2.6)
        else:
            radius = 66 + abs(rng.gauss(0, 20)) + 7 * abs(lift)
        angle = (
            2 * math.pi * group / len(GROUPS)
            + turn
            + rng.gauss(0, 0.13)
            + radius * 0.021
        )
        height = (lift * 2.2 + rng.gauss(0, 1.6)) * (0.5 + 16 / (radius + 12))
        positions[name] = (radius * math.cos(angle), height, radius * math.sin(angle))
    return positions


def main():
    raw = json.loads((REPO / "build/proof-galaxy/raw.json").read_text())
    deps, missing = named_deps(raw)
    if ROOT not in deps:
        raise SystemExit(f"build.py: {ROOT} is not in the export")
    for name, _ in LANDMARKS:
        if name not in deps:
            raise SystemExit(f"build.py: landmark {name} is not in the export")
    depth = cone(deps, ROOT)
    names = sorted(deps)
    index = {name: i for i, name in enumerate(names)}
    positions = place(names, raw, depth)
    sessions = sorted({raw[n]["session"] for n in names})
    proof_map = json.loads(
        (REPO / "build/isabelle-html/assets/proof-map.json").read_text()
    )
    pages = {theory: path for theory, _, path in proof_map["theories"]}
    data = {
        "root": index[ROOT],
        "groups": [[label, colour] for label, colour, _ in GROUPS],
        "sessions": [[s, group_of(s)] for s in sessions],
        "pages": {
            t: pages[t] for t in sorted({n.split(".")[0] for n in names}) if t in pages
        },
        "landmarks": [[index[name], title] for name, title in LANDMARKS],
        "names": names,
        "session": [sessions.index(raw[n]["session"]) for n in names],
        "line": [raw[n]["line"] for n in names],
        "library": [raw[n]["library"] for n in names],
        "position": [round(c, 2) for n in names for c in positions[n]],
        "deps": [sorted(index[d] for d in deps[n]) for n in names],
    }
    body = json.dumps(data, separators=(",", ":"), ensure_ascii=False)
    (HERE / "data.js").write_text(
        "// Generated by build.py from Isabelle's proof derivations. Do not edit.\n"
        f"const GALAXY = {body};\n"
    )
    print(
        f"{len(names)} facts, {sum(map(len, deps.values()))} proof links;"
        f" the root rests on {len(depth) - 1} of them, up to {max(depth.values())} steps deep;"
        f" {len(missing)} references not exported"
    )
    print(Counter(depth.values()))


if __name__ == "__main__":
    main()
