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
bash round3/verify.sh
bash round4/verify.sh
bash round5/verify.sh
python3 round6/boundary.py
python3 round6/audit.py | diff -u round6/audit.tsv -
python3 round6/check.py | diff -u round6/results.tsv -
bash round7/verify.sh
echo 'All finite checks passed.'
if [[ "${1:-}" == "--lean" ]]; then
    bash round7/verify-lean.sh
    packet="$PWD"
    cd "${JOINT_ROOT:-../../../joint-fertility}"
    lake build Joint.Reduction
    for src in Descent.lean round3/BalanceBound.lean round4/Prime{223,233,283}.lean round5/Progression.lean round5/Row17.lean round6/CutBound.lean; do
        report=$(lake env lean "$packet/$src") || { printf '%s\n' "$report"; exit 1; }
        printf '%s\n' "$report"
        if [[ "$report" == *sorryAx* ]]; then exit 1; fi
    done
fi
