#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 initial.py | diff -u initial.tsv -
python3 forward.py | diff -u forward.tsv -
python3 mixed.py | diff -u mixed.txt -
echo 'Round seven finite checks passed.'
if [[ "${1:-}" == "--lean" ]]; then
    bash verify-lean.sh
fi
