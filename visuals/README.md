# Soundness film

`soundness-film/index.html` is a scroll-driven 3D film that follows
`docs/readme-figures/contexts.vimp` from source to verdict. Open it in a browser;
it needs a network connection for Three.js and the fonts, but no server. Press
Play, or step with the arrow keys. Its last scene links to the proof galaxy on
the project site (`pages/proof-galaxy.html`).

## What is real and what is staged

The intervals, contexts and verdicts are parsed from `cli/voblint` output, and
the solver's questions, seeds and updates from its `--trace`, in order. Queries
for the unreachable point `pp1` of `bump` are left out.

The run's steps, stores and activation trace are written out in `film.js`. The
five obligations of `activation_coverage` are illustrated on single stores, and
the inequalities shown with them are simplified.

## Refresh the data

```sh
python3 visuals/soundness-film/data.py    # needs cli/voblint (pixi run cli-build)
```
