#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for check in words projection spectral pairs shared; do
    python3 -B "$check.py" | diff -u "$check.txt" -
    echo "$check passed"
done
if [[ "${1:-}" == --lean ]]; then
    here=$PWD
    cd ../../../../../formalizations/prime-quarter
    lake env lean "$here/Projection.lean" | diff -u "$here/projection-lean.txt" -
    echo 'Lean finite projection and axiom report passed'
fi
