#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 check_targets.py | diff -u targets.tsv -
python3 coverage.py | diff -u coverage.tsv -
for p in 223 233 283; do
    python3 build_lean.py "$p" | diff -u "Prime$p.lean" -
done
for file in progression density seeds density_one unified balance-three check_series; do
    python3 "$file.py"
done
"${CXX:-c++}" -std=c++17 -O3 search.cpp -o "$tmp/search"
"$tmp/search" 53 13 | awk '{print $1,$2}' > "$tmp/cpp"
python3 series.py 53 13 | awk '{print $1,$3}' | diff -u "$tmp/cpp" -
"$tmp/search" 283 35 | diff -u search-results.txt -
for file in general_hare variable_hare crt_hare; do
    python3 "$file.py"
done
python3 verify_order.py --limit 11 --extra 8 | diff -u expanded.tsv -
