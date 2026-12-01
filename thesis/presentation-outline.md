# Thesis presentation outline

Title (as the thesis): **Voblint: Towards a Verified Goblint-Style Analysis Pipeline in Isabelle/HOL**

Target: **20 minutes, excluding questions**, 25 main slides planned at 19:05. Audience: computer-science students and
examiners who know programming but not necessarily abstract interpretation,
Isabelle, or proof assistants.

This replaces the first text-heavy draft. The slides should rely on figures, so
each slide carries at least one figure, often two. On-slide text is at most the
title, which states the slide's claim, plus one line. The argument lives in the
speaker notes.

## What the audience should take away

1. Machines now check large proofs in mathematics and in industrial software.
   A checker, however, establishes only that the proof proves the statement as
   written. Whether the statement and definitions say what we mean stays a
   human question.
2. A static analyzer answers questions about all runs at once, and analyzers
   have bugs that give confident wrong answers.
3. Calling contexts are what make interprocedural analysis precise, and they
   also make its soundness proof hard.
4. Voblint proves soundness as a chain of set inclusions from source executions
   to the analyzer's report, and it names exactly what stays outside the proof.
5. The analyzer runs (in the browser), it is precise on examples, and it was
   expensive to build, with substantial AI assistance.

Point 1 is the frame for the whole talk. The trust-boundary slide (14) answers
it for Voblint.

## Narrative

The opening starts from Goblint as a black box and explains abstract
interpretation on a small example, then shows that analyzers give wrong
answers and that machine-checked proofs are now common. The middle introduces
Voblint, VIMP and its semantics, and walks the soundness chain at one program
point: compile, split by context, solve, activation traces, and the five rules
of the cover. The demo is live in the browser playground. The ending covers
what this means for Goblint, the outlook towards C, and a conclusion that
mirrors the opening's Goblint picture.

| # | Slide | Time |
| --- | --- | --- |
| 1 | Voblint | 0:20 |
| 2 | Goblint: an abstract interpreter for C | 0:35 |
| 3 | Tests check some runs. An analysis covers all of them. | 0:25 |
| 4 | Abstract interpretation computes with sets of states | 0:45 |
| 5 | Goblint is a large program, and its claims can be wrong | 0:40 |
| 6 | Not a single case: Goblint's issues labeled unsound | 0:10 |
| 7 | Machine-checked proofs are everywhere now | 0:40 |
| 8 | Voblint: Goblint's architecture, with a proof | 0:45 |
| 9 | What the user sees: four verdicts | 0:35 |
| 10 | Our language: VIMP, a small C | 0:45 |
| 11 | A semantics defines what a program does | 0:45 |
| 12 | What we prove: each set lies inside the next | 0:50 |
| 13 | Compile: every source run is a graph run | 0:35 |
| 14 | Split each procedure by context | 0:45 |
| 15 | Solve: one state per (node, context) | 0:35 |
| 16 | The usual collecting semantics forgets the caller | 0:45 |
| 17 | Activation traces: runs, as terms | 0:45 |
| 18 | Grouped by activation: each call remembers its caller | 0:35 |
| 19 | Cover: five simple rules | 1:05 |
| 20 | The end-to-end theorem | 0:50 |
| 21 | Now: the formalization (interactive) | 1:20 |
| 22 | What runs, and what holds it up | 0:30 |
| 23 | What Voblint supports | 0:35 |
| 24 | Now: the playground (interactive) | 1:50 |
| 25 | What this means for Goblint | 0:40 |
| 26 | Next: grow VIMP towards C | 0:40 |
| 27 | Conclusion: claims with a proof | 0:25 |
| 28 | Thank you | 0:05 |

Total 19:05. Figures and sources are named in each slide's `sources:` line and speaker notes in `presentation/slides.typ`.

## Sources for the proof milestones (slide 7)

**Checked** means the primary source was read on the given date; **to check**
means only a lead.

- Kepler conjecture (Flyspeck), HOL Light and Isabelle. **Checked**
  2026-11-28 at [arXiv 1501.02155](https://arxiv.org/abs/1501.02155),
  submitted January 2015.
- Liquid Tensor Experiment, Lean, completed 14 July 2022. **Checked**
  2026-11-28 at the [Lean blog](https://leanprover-community.github.io/blog/posts/lte-final/).
- BB(5) = 47,176,870, Coq. **Checked** 2026-11-28 at
  [arXiv 2509.12337](https://arxiv.org/abs/2509.12337); the slide uses the
  2025 preprint date.
- seL4 (`klein09`) and AWS Nitro (`aws26nitro`): checked in
  `docs/THESIS_READING_NOTES.md`. CompCert (`leroy09`): thesis citation.
- Navier–Stokes with smooth forcing, OpenAI, 8 September 2026, Lean:
  **checked** 2026-09-21 in the reading notes (`openai26ns*`); its review is
  self-assessed.
- Riemann Hypothesis, Lean library released by Levent Alpöge on
  20 November 2026, credited "with Claude" in the cleanup repository. On
  21 November the Lean FRO and the Mathlib Initiative certified that it
  compiles, passes the kernel and independent checkers, and proves Mathlib's
  `RiemannHypothesis`. **Checked** 2026-11-28 at the
  [Lean blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
  and the [repository](https://github.com/leanprover-community/riemann-hypothesis).
  Recheck the status the week of the talk.
- [Bastounis, Circelli, Hansen, arXiv 2610.08144](https://arxiv.org/abs/2610.08144)
  (6 October 2026): the slide quotes the abstract, **checked** 2026-11-28.
  Read the paper before discussing its argument.
- Not on the slides until checked: Four Colour Theorem, Feit–Thompson, Fermat's
  Last Theorem in Lean (Anthropic, September 2026), the unforced Navier–Stokes
  result (Buckmaster and Alpöge, 20 November 2026; secondary sources only),
  the Axiom formalizations, AWS Cedar.
