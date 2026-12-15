#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for name in products matrix dense dense_check rigidity profile; do
    python3 -B "$name.py" | diff -u "$name.txt" -
    echo "$name passed"
done
if [[ "${1:-}" == "--lean" ]]; then
    bash verify-lean.sh
fi
