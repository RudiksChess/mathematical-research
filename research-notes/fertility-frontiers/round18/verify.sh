#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for name in analytic arithmetic transfer rows quarter roots rigidity moments energy; do
  python3 -B "$name.py" | diff -u "$name.txt" -
  echo "$name passed"
done
if [[ "${1:-}" == "--prior" ]]; then
  bash ../round17/verify.sh --lean
fi
