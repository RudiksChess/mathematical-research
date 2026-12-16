#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for test in checks structure_check branching lower_new upper_new; do
  python3 -B "$test.py" | diff -u "$test.txt" -
  echo "$test passed"
done
python3 -B inventory.py 512 --audit | diff -u inventory.txt -
echo 'Python comparison through 512 passed'
if [[ "${1:-}" == --lean || "${1:-}" == --full ]]; then
  (
    cd ../../../formalizations/prime-quarter
    export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
    lake build Quarter.Guard Quarter.Layout
    path=../../research-notes/fertility-frontiers/typical-quarter
    lake env lean "$path/Loss.lean" | diff -u "$path/loss.txt" -
    lake env lean "$path/Pairs.lean" | diff -u "$path/pairs.txt" -
  )
  echo 'Lean and declaration checks passed'
fi
if [[ "${1:-}" == --lean || "${1:-}" == --full ]]; then
  bash audit/verify.sh --lean
else
  bash audit/verify.sh
fi
if [[ "${1:-}" == --full ]]; then
  bash census.sh --full
  bash audit/prefix.sh
fi
