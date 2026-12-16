#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for name in inputs projection schedule three balanced distinct twins capacity sharp pressure; do
  python3 -B "$name.py" | diff -u "$name.txt" -
  echo "$name passed"
done
if [[ "${1:-}" == --lean ]]; then
  cd ../../../../formalizations/prime-quarter
  tq=../../research-notes/fertility-frontiers/typical-quarter/audit
  lake env lean "$tq/Balanced.lean" | diff -u "$tq/balanced-lean.txt" -
  lake env lean "$tq/Ratios.lean" | diff -u "$tq/ratios-lean.txt" -
  echo "balanced and ratio Lean checks passed"
fi
