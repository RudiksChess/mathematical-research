#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 check_five.py | diff -u five-results.txt -
python3 crosscheck.py | diff -u crosscheck.txt -
python3 moments.py | diff -u moments.tsv -
python3 agreement.py | diff -u agreement.tsv -
python3 common_check.py
python3 short_hare.py
python3 check_tortoise.py
bash round2/verify.sh
echo 'All finite checks passed.'
if [[ "${1:-}" == "--lean" ]]; then
    src="$PWD/Descent.lean"
    cd "${JOINT_ROOT:-../../../joint-fertility}"
    lake build Joint.Reduction
    lake env lean "$src"
fi
