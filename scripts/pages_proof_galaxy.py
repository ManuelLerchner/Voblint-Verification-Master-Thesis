#!/usr/bin/env python3
"""Turn the exported proof dependencies into the galaxy's JSON.

Reads build/proof-galaxy/raw.json (see scripts/mk/proof-galaxy.sh). Isabelle-internal facts are
followed through: if a proof uses an internal fact, the edge goes to the named
facts that one uses. A star is a fact a user can refer to by name.
"""

import argparse
import json
import math
import random
from collections import defaultdict, deque
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
ASSETS = REPO / "build/isabelle-html/assets"
ROOT = "Analysis_Certified.run_voblint_source_sound"

# Label, colour, sessions. The order is the walk around the galaxy.
GROUPS = [
    ("Source language and graph", "#4d76b5", ["VIMP", "CFG", "Compile"]),
    ("Top-down solver (prior work)", "#b08a1e", ["TD"]),
    (
        "Solver bridge and framework",
        "#c8643c",
        ["Solver", "Framework", "Routing", "Exec"],
    ),
    ("Abstract domains", "#3f9562", ["Domain", "Nonrelational"]),
    (
        "Analyses",
        "#b85c85",
        [
            f"Analysis_{a}"
            for a in ("Sign", "Interval", "Parity", "Congruence", "Int", "Relational")
        ],
    ),
    ("Results and run_voblint", "#7d58b0", ["Result", "CLI", "Codegen"]),
    ("Examples and regressions", "#87919a", ["Examples"]),
]

# The guided tour follows the thesis talk: (chapter, stops), and each stop is
# (fact, kind, title, one plain sentence). Definitions appear as the fact that
# Isabelle generates from them.
TOUR = [
    (
        "End-to-end results",
        [
            (
                ROOT,
                "Theorem",
                "The end-to-end theorem",
                "Every store a finite source run reaches lies in the published result, at every point where the run is observed.",
            ),
            (
                "Analysis_Certified.run_voblint_check_sound",
                "Theorem",
                "Every reached check is listed soundly",
                "When a run is about to execute a check, the report lists that check, never as DEAD, and a PROVED or REFUTED verdict is right for the run.",
            ),
            (
                "Analysis_Certified.run_voblint_proved",
                "Corollary",
                "PROVED means it holds",
                "The condition of a PROVED check holds in every store collected at its point.",
            ),
            (
                "Analysis_Certified.run_voblint_dead_check_unreached",
                "Corollary",
                "DEAD means unreachable",
                "No store is collected at the point of a DEAD check.",
            ),
            (
                "Analysis_Certified.run_voblint_arithmetic_safe",
                "Theorem",
                "No warning, no division by zero",
                "At a point without an arithmetic warning, no collected store divides by zero.",
            ),
            (
                "Example_End_To_End_Certificate.certificate_demo_source_certified",
                "Example",
                "One program, fully certified",
                "A concrete program with its report and a finished run, which shows that the end-to-end theorem is not empty.",
            ),
        ],
    ),
    (
        "Language and graph",
        [
            (
                "VIMP_Proc.pstep.intros",
                "Definition",
                "Source steps",
                "The small-step rules of VIMP, the small C-like source language.",
            ),
            (
                "CFG_Exec.cstep.intros",
                "Definition",
                "Graph steps",
                "How a control-flow graph runs: a node, a store and a stack.",
            ),
            (
                "Simulation_Preservation.csim_step",
                "Theorem",
                "The graph simulates the source",
                "The compiled graph can follow every step of the source program.",
            ),
        ],
    ),
    (
        "Activation traces",
        [
            (
                "Activation_Trace_Def.valid_activation_trace.intros",
                "Definition",
                "Valid activation traces",
                "The rules root, intra, call and ret that build a run as a tree of calls.",
            ),
            (
                "Source_To_Trace.source_run_has_activation_trace",
                "Theorem",
                "Every source run has a trace",
                "Links a run of the source program to a valid activation trace.",
            ),
            (
                "Activation_Trace_Context.activation_context_rel.intros",
                "Definition",
                "The context of a trace",
                "Reads off the calling contexts that belong to a trace.",
            ),
            (
                "Activation_Trace_Context.activation_collect_def",
                "Definition",
                "Stores by point and context",
                "𝒜(v, c): the stores of all traces that end at v and have context c.",
            ),
            (
                "Activation_Trace_Collect.node_collect_eq_Union_activation_of_has_context",
                "Theorem",
                "Splitting by context loses nothing",
                "If every trace has a context, the 𝒜(v, c) together give all stores collected at v.",
            ),
        ],
    ),
    (
        "Abstract domains",
        [
            (
                "Parity_Domain.parity_plus_sound",
                "Lemma",
                "Adding parities",
                "The abstract sum of two parities covers every concrete sum.",
            ),
            (
                "Congruence_Arithmetic.congruence_mod_sound",
                "Lemma",
                "The remainder rule Goblint got wrong",
                "The congruence rule for % covers C's remainder, which truncates toward zero.",
            ),
        ],
    ),
    (
        "Equations and solver",
        [
            (
                "Activation_Trace_Abstract.activation_coverage_def",
                "Definition",
                "The five obligations",
                "Init, Intra, Call, Return and Total: what a cover has to satisfy.",
            ),
            (
                "Activation_Backbone.activation_collect_sound",
                "Theorem",
                "A cover contains every trace",
                "Whatever meets the five obligations covers 𝒜(v, c) everywhere.",
            ),
            (
                "Routed_Context.routed_context.activation_collect_dg_sound",
                "Theorem",
                "A solution meets the obligations",
                "A solution of the equation system covers the stores of every admitted context.",
            ),
            (
                "TD_side_upd_rule.TD_side_upd_rule.partial_post_solution",
                "Theorem",
                "The solver returns a solution",
                "When the top-down solver terminates, its answer satisfies the system on every unknown it solved. Prior work, reused here.",
            ),
        ],
    ),
]
STOPS = [stop for _, stops in TOUR for stop in stops]
RESULTS = [stop[0] for stop in TOUR[0][1]]


def group_of(session):
    name = session.removeprefix("Voblint_")
    for i, (_, _, sessions) in enumerate(GROUPS):
        if name in sessions or (name.startswith("Examples") and "Examples" in sessions):
            return i
    raise SystemExit(f"pages_proof_galaxy.py: session {session} belongs to no group")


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
    Facts the root does not use sit further out on the same arm. The other
    end-to-end results circle the root, so they are easy to find.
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
        if name in RESULTS:
            angle = 2 * math.pi * RESULTS.index(name) / (len(RESULTS) - 1)
            positions[name] = (17 * math.cos(angle), 3.0, 17 * math.sin(angle))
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
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--raw", type=Path, default=REPO / "build/proof-galaxy/raw.json"
    )
    parser.add_argument("--map", type=Path, default=ASSETS / "proof-map.json")
    parser.add_argument("--out", type=Path, default=ASSETS / "proof-galaxy.json")
    args = parser.parse_args()
    raw = json.loads(args.raw.read_text())
    deps, missing = named_deps(raw)
    if absent := [name for name, *_ in STOPS if name not in deps]:
        raise SystemExit(f"pages_proof_galaxy.py: not in the export: {absent}")
    depth = cone(deps, ROOT)
    names = sorted(deps)
    index = {name: i for i, name in enumerate(names)}
    positions = place(names, raw, depth)
    sessions = sorted({raw[n]["session"] for n in names})
    proof_map = json.loads(args.map.read_text())
    pages = {theory: path for theory, _, path in proof_map["theories"]}
    data = {
        "root": index[ROOT],
        "groups": [[label, colour] for label, colour, _ in GROUPS],
        "sessions": [[s, group_of(s)] for s in sessions],
        "pages": {
            t: pages[t] for t in sorted({n.split(".")[0] for n in names}) if t in pages
        },
        "tour": [
            [chapter, [[index[name], *about] for name, *about in stops]]
            for chapter, stops in TOUR
        ],
        "names": names,
        "session": [sessions.index(raw[n]["session"]) for n in names],
        "line": [raw[n]["line"] for n in names],
        "library": [raw[n]["library"] for n in names],
        "position": [round(c, 2) for n in names for c in positions[n]],
        "deps": [sorted(index[d] for d in deps[n]) for n in names],
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))
    print(
        f"{len(names)} facts, {sum(map(len, deps.values()))} proof links;"
        f" the root rests on {len(depth) - 1} of them, up to {max(depth.values())} steps deep;"
        f" {len(missing)} references not exported"
    )


if __name__ == "__main__":
    main()
