#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python3 -B checks.py | diff -u checks.txt -
python3 -B inventory.py 512 --audit | diff -u inventory.txt -
echo 'Budgets, shifts, CRT and 97 prime offset sets passed'
