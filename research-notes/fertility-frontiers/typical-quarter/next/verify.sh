#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B simultaneous.py | diff -u simultaneous.txt -
echo "Inverse counting and common prime OK"
python3 -B uniform_checks.py
python3 -B diagonals.py --audit-labels
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all uniform_cover.cpp -o "$work/cover"
python3 -B uniform_labels.py | "$work/cover" | diff -u uniform_cover.txt -
echo "Odd residue cover OK"
python3 -B branches.py
python3 -B diagonals.py
