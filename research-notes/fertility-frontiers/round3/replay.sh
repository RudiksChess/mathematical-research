#!/usr/bin/env bash
# Optional full replay of the two large prime-search tables.
set -euo pipefail
cd "$(dirname "$0")"
root=${JOINT_ROOT:-../../../../joint-fertility}
ref=978bf0b1ac057af844fc65b995aac45eac16ad77
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in diagonal.cpp middle.cpp interval.hpp; do
    git -C "$root" show "$ref:scripts/$file" > "$tmp/$file"
done
for name in diagonal middle; do
    "${CXX:-c++}" -O3 -std=c++17 "$tmp/$name.cpp" -o "$tmp/$name"
done
"$tmp/diagonal" 7 | diff -u diagonal-seven.txt -
"$tmp/middle" 12 | diff -u middle-twelve.txt -
echo 'Both prime-search replays matched.'
