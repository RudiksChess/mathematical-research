#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
case "${1:-}" in
  "") cap=1024; limit=4096 ;;
  --full) cap=4096; limit=131072 ;;
  *) echo "Usage: bash census.sh [--full]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for program in census packing; do
  clang++ -std=c++17 -O3 -fsanitize=undefined,unsigned-integer-overflow \
    -fno-sanitize-recover=all "$program.cpp" -o "$tmp/$program"
done
"$tmp/census" "$cap" --original > "$tmp/old"
"$tmp/census" "$cap" > "$tmp/new"
"$tmp/packing" "$limit" > "$tmp/raw"
python3 -B summarize.py compare "$tmp/raw" "$tmp/old" "$tmp/new" "$cap" > "$tmp/comparison"
python3 -B summarize.py "$tmp/raw" "$limit" "$tmp/counts" > "$tmp/distribution"
if [[ "$cap" == 4096 ]]; then
  diff -u comparison.txt "$tmp/comparison"
  diff -u distribution.txt "$tmp/distribution"
  diff -u counts.csv "$tmp/counts"
else
  head -n "$(wc -l < "$tmp/counts")" counts.csv | diff -u "$tmp/counts" -
  cat "$tmp/comparison"
fi
echo "Census checks passed through $limit with matrix comparison through $cap"
