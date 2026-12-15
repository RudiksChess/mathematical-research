#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 rectangle.py | diff -u rectangle.tsv -
python3 pairs.py | diff -u pairs.txt -
python3 heights.py | diff -u heights.tsv -
python3 check_finite.py | diff -u finite.tsv -
python3 row17.py | diff -u Row17.lean -
python3 finite_cover.py | diff -u finite-cover.txt -
python3 one_divisor.py | diff -u one-divisor.txt -
python3 one_divisor_check.py | grep -Fx 'Recipe checks 90'
python3 rate_hare.py | diff -u rate-hare.txt -
echo "Round five finite checks passed."
