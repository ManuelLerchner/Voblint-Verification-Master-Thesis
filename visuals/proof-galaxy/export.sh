#!/usr/bin/env bash
# Export the proof dependencies of every project fact into
# build/proof-galaxy/raw.json, on the built Voblint_Examples heap.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../../scripts/mk/require-afp.sh"
cd "$REPO_ROOT"
OUT="$REPO_ROOT/build/proof-galaxy"
mkdir -p "$OUT"
# The statement exporter already knows every project theory to import.
python3 thesis/tools/entity_deps.py --export-theory "$OUT/Entity_Deps.thy"
{
  sed -n '/^theory/,/^begin/p' "$OUT/Entity_Deps.thy" | sed 's/^theory Entity_Deps/theory Proof_Deps/'
  printf 'ML_file "%s/visuals/proof-galaxy/proof_deps.ML"\n' "$REPO_ROOT"
  printf 'ML \\<open>File.write (Path.explode "%s/raw.json") (Proof_Deps.json ["Voblint", "TD"] \\<^theory>)\\<close>\nend\n' "$OUT"
} > "$OUT/Proof_Deps.thy"
rm "$OUT/Entity_Deps.thy"
"$ISABELLE" process_theories -d "$AFP" -d "$TD_DIR" -d "$REPO_ROOT" \
  -l Voblint_Examples -D "$OUT" Proof_Deps
echo "wrote $OUT/raw.json"
