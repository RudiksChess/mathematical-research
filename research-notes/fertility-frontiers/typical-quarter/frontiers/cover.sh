#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra cover.cpp -o "$work/cover"
python3 -B cover_labels.py | "$work/cover" | diff -u cover.txt -
echo "All five-factor residue checks passed"
if [[ "${1:-}" == "--audit" ]]; then
    python3 -B - <<'PY'
import cover_labels as c
import diagonals

c.ui.PERIOD = c.BASE * c.prod(c.AUXILIARIES)
c.check_example(c.ui.pool())
diagonals.audit_labels()
PY
fi
