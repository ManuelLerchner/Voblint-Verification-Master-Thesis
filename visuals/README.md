# Visual explainers

Two standalone pages. Open the `index.html` files in a browser; they need a
network connection for Three.js and the fonts, but no server.

- `soundness-film/`: a scroll-driven 3D film that follows
  `docs/readme-figures/contexts.vimp` from source to verdict, then breaks the
  remainder rule. Press Play, or step with the arrow keys.
- `proof-galaxy/`: every named fact of the development as a star. Selecting one
  lights up what its proof rests on, or what rests on it.

## What is real and what is staged

The film's intervals, contexts and verdicts are parsed from `cli/voblint`
output. The run's steps and stores are written out in `film.js`. The broken
remainder rule is a simulation of goblint/analyzer issue 1156, and the page says so. The
unreachable point `pp1` of `bump` is left out.

The galaxy's edges are proof dependencies from the kernel's derivations, unlike
those of `pages/proof-map.html`, which are statement references. Internal facts
are followed through to the named facts they use. Generated facts such as
`.simps` count as named, so the number of stars exceeds the number of lemmas
written by hand. Positions encode the session group (angle) and the distance
from `run_voblint_source_sound` (radius); the scatter is random with a fixed seed.

## Refresh the data

```sh
python3 visuals/soundness-film/data.py    # needs cli/voblint (pixi run cli-build)
visuals/proof-galaxy/export.sh            # needs the built Voblint_Examples heap, about 3 min
python3 visuals/proof-galaxy/build.py     # also reads build/isabelle-html/assets/proof-map.json
```
