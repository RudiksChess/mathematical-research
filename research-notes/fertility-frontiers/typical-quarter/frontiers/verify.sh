#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for check in letters schedule wordcheck sieve middle six; do
    echo "Running $check"
    python3 -B "$check.py"
done
python3 -B treebound.py | diff -u treebound.txt -
python3 -B treesample.py | diff -u treesample.txt -
python3 -B mixed_bound.py | diff -u mixed_bound.txt -
python3 -B mixed.py | diff -u mixed.txt -
echo "Branching certificates and samples reproduced"
bash cover.sh --audit
echo "All frontier checks passed"
