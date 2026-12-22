# Site sources

`pixi run pages-dev` serves the explainer, animation, playground, profiling page and proof map
at `http://localhost:8000`. The proof map is `proof-map.html`, and its third
view is `proof-galaxy.html`.

## Animation

`animation.html` is a scroll-driven 3D film that follows
`data/animation/count.vimp` from source to verdict. `animation.js` draws it.
`pixi run animation-data` refreshes `animation-data.js` from Voblint's output:

- the intervals, contexts and verdicts;
- the equations, one per program point and context, from the edges of the graph
  snapshot. The script fails if they read other points than the solver's trace;
- the solver's steps, from `--trace`;
- the verdicts, division reports and expression values of
  `data/animation/divide.vimp`, the same program with two divisions, for the last
  scene. An expression's value is read from an extra variable that takes it just
  before its line.

Program points that Voblint reports as unreachable are left out of the graph,
the equations and the steps.

The run's steps, stores and activation trace are written out in `animation.js`.
The source-level scene stops once per line, which is coarser than `pstep`. The
sets 𝒞 and 𝒜 are filled from the same run, shown at the loop head.
The five obligations of `activation_coverage` are illustrated on single stores.

## Gallery and preview images

`gallery.html` shows still images of the site's figures, so that image search can
find them and other pages can link to them. Two of them,
`docs/images/animation-overview.png` and `docs/images/proof-galaxy-overview.png`,
are also the pictures shown when those pages are shared.

With `pixi run pages-dev` running and the Playwright install described in
`capture_readme_figures.mjs`, `node scripts/capture_gallery.mjs [name...]` takes
them again. `pixi run gallery-check` fails when a figure changed after its image
was taken. The playground and proof-map images have their own capture scripts.

## Proof-map data

The JSON is generated at `build/isabelle-html/assets/proof-map.json`, under the
existing ignored build directory. `isabelle-html-build` generates it after the
HTML, so the same artifact supplies both the map and its documentation links in
CI. The Pages build copies it with the HTML; the development server serves it
through its existing HTML layer.

After building the Isabelle heaps and HTML, `pixi run proof-map-data` refreshes
just the map. The generator, source-page logic and styles are tracked; JSON is
not. A missing export produces a visible error instead of invented sample data.

Nodes are all entities in the Isabelle export, including generated facts. Edges
are statement/specification references, not proof dependencies. Wheel radial
layers use reference distance from the selected main results; disconnected
entities occupy the outer band. Session colors use the same dependency depths and CSS palette as the strata figure. The overview samples
ordinary marks deterministically and reveals them on zoom. Highlighted results
remain visible and become cards at close range. Main results are explicitly
listed in `proof-map.js`, following `docs/THEOREM_MAP.md`.

Checks: `pixi run pages-lint`, `pixi run pages-links`, and
`python3 -m unittest discover -s tests -p test_pages_proof_map.py`.

## Proof-galaxy data

`proof-galaxy.html` draws proof dependencies: which facts each proof uses,
read from the kernel's derivations by `scripts/mk/proof_deps.ML`. Internal facts
are followed through to the named facts they use. Generated facts such as
`.simps` count as named, so there are more stars than lemmas written by hand.

`isabelle-html-build` writes `build/isabelle-html/assets/proof-galaxy.json` after
the proof map's data. `pixi run proof-galaxy-data` refreshes just this file from
the built Voblint_Examples heap in about 3 minutes; it reads `proof-map.json`
for the documentation links.

The guided tour is the `TOUR` list in `scripts/pages_proof_galaxy.py`, in the
order of the thesis talk. The script fails if a listed fact no longer exists.
Angle encodes the session group and radius the distance from
`run_voblint_source_sound`. The other end-to-end results are placed on a ring
around it by hand. The scatter is random with a fixed seed.

## Treemap screenshot

With `pages-dev` running and Playwright installed as for
`capture_readme_figures.mjs`, run `node scripts/capture_proof_map.mjs`.
It captures the treemap without browser controls and writes identical images
for the site and thesis. `pixi run proof-map-figure` checks both copies and
capture-source hashes. The metadata records the Isabelle export behind this
snapshot; regenerate the screenshot when refreshing the published corpus.
