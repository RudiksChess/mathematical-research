#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for name in inverse seeds recursive_check transfer_check prime_example; do
    python3 -B "$name.py" | diff -u "$name.txt" -
    echo "$name passed"
done
