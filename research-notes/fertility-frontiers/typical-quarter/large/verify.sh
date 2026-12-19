#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for check in review patterns upper review_catalogue arithmetic markers prime five projections/check projections/sieve; do
    python3 -B "$check.py" | diff -u "$check.txt" -
    echo "$check passed"
done
bash high/verify.sh "${1:-}"
if [[ "${1:-}" == --full ]]; then
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    clang++ -O3 -std=c++17 -DFORK_CENSUS -fsanitize=undefined,unsigned-integer-overflow \
      -fno-sanitize-recover=all ../packing.cpp -o "$tmp/packing"
    "$tmp/packing" 65536 > "$tmp/forks.csv"
    python3 -B forks.py "$tmp/forks.csv" | diff -u forks.txt -
    echo 'Fork census and prefix hash passed'
fi
