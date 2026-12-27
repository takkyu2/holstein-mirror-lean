#!/usr/bin/env bash
# One topologically scheduled clean build. No second serial build.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
[[ $# == 0 ]] || { echo 'usage: VERIFY_JOBS=4 scripts/verify.sh' >&2; exit 2; }
JOBS=${VERIFY_JOBS:-4}
[[ $JOBS =~ ^[1-4]$ ]] || { echo 'VERIFY_JOBS must be in 1..4.' >&2; exit 2; }
python3 -B scripts/measure.py "$JOBS"
echo 'PASS  source checks, fresh build, axiom audit and both kernel checks'
