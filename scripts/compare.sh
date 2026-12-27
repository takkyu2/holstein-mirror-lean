#!/usr/bin/env bash
# Reuse the exact isolated build attestations. Never rebuild or edit comparator.json.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
root=$(pwd -P)
dir=$(mktemp -d "$root/.lake/compare.XXXXXXXX")
config="$dir/config.json"
trap 'rm -f -- "$config" "$dir"/{targets,Challenge.path,Solution.path,Challenge.module,Solution.module}' EXIT
echo "Isolated comparison directory ${dir##*/}"
python3 -B scripts/verify.py prepare "$dir"
prefix=$(lean --print-prefix)
read -r -a targets < "$dir/targets"
for module in Challenge Solution; do
  read -r path < "$dir/$module.path"
  read -r imported < "$dir/$module.module"
  echo "Exporting $imported"
  LEAN_PATH="$path" /usr/bin/time -f "export $module elapsed_s=%e max_process_rss_KiB=%M exit=%x" \
    "$prefix/bin/leanexport" "$imported" -- "${targets[@]}" > "$dir/$module.ndjson"
  (cd "$dir" && wc -c "$module.ndjson" && sha256sum "$module.ndjson" | tee -a hashes)
done
echo 'Comparing declarations, running con-ron --jobs=2 --verified and Lean default'
/usr/bin/time -f 'comparator elapsed_s=%e max_process_rss_KiB=%M exit=%x' \
  lake comparator --config "$config" \
    --challenge-from-export "$dir/Challenge.ndjson" \
    --solution-from-export "$dir/Solution.ndjson" 2>&1 | tee "$dir/comparator.log"
grep -Fxq 'con-ron kernel accepts the solution' "$dir/comparator.log"
grep -Fxq 'Lean default kernel accepts the solution' "$dir/comparator.log"
[[ $(grep -c ' kernel accepts the solution' "$dir/comparator.log") == 2 ]]
(cd "$dir" && sha256sum -c hashes)
python3 -B scripts/verify.py accepted "$dir"
