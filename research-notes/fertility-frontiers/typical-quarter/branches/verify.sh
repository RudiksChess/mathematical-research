#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for test in cube depth plant frequencies middle sieve inventory_audit inventory; do
    python3 -B "$test.py" | diff -u "$test.txt" -
    echo "$test passed"
done
( python3 -B typical.py && python3 -B typical_schedule.py && python3 -B typical_check.py ) | diff -u typical.txt -
echo "typical passed"
if [[ " $* " == *" --lean "* ]]; then
    here=$PWD
    ( cd ../../../../formalizations/prime-quarter && lake env lean "$here/Cube.lean" ) | diff -u lean.txt -
    echo "Lean arithmetic and axiom checks passed"
fi
if [[ " $* " == *" --cover "* ]]; then
    bash cover.sh --audit | diff -u cover-audit.txt -
    echo "Cover and direct donor checks passed"
fi
