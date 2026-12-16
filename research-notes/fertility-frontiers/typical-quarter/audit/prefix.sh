#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
clang++ -std=c++17 -O3 -DPREFIX_CENSUS -fsanitize=undefined,unsigned-integer-overflow \
    -fno-sanitize-recover=all ../packing.cpp -o "$tmp/prefix"
"$tmp/prefix" 65536 > "$tmp/prefix.csv"
python3 -B prefix.py "$tmp/prefix.csv" 65536 | diff -u prefix.txt -
echo 'Prefix census passed'
clang++ -std=c++17 -O3 -DPREFIX_CENSUS -fsanitize=undefined,unsigned-integer-overflow \
    -fno-sanitize-recover=all ../census.cpp -o "$tmp/matrix-prefix"
"$tmp/matrix-prefix" 4096 > "$tmp/matrix.csv"
head -n 565 "$tmp/prefix.csv" | cmp "$tmp/matrix.csv" -
echo 'Matrix prefix comparison passed through 4096'
