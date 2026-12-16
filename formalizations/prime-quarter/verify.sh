#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build Quarter
lake env lean Audit.lean | python3 -B check_axioms.py Audit.lean
lake env lean -DwarningAsError=true Rows.lean | python3 -B check_axioms.py Rows.lean
python3 -B adversary.py | diff -u adversary.txt -
if [[ "${1:-}" == "--replay" ]]; then
  lake env leanchecker -v Quarter
fi
