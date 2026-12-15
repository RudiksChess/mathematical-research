#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for name in checks tree arithmetic sieve; do
    python3 -B "$name.py" | diff -u "$name.txt" -
    echo "$name passed"
done
