#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for name in collisions sieve survival bonus quartic; do
    python3 -B "$name.py" | diff -u "$name.txt" -
    echo "$name passed"
done
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
for name in classify jets; do
    suffix=csv
    if [[ "$name" == jets ]]; then suffix=txt; fi
    clang++ -std=c++17 -O3 -fsanitize=unsigned-integer-overflow -fno-sanitize-recover=all "$name.cpp" -o "$tmp/$name"
    "$tmp/$name" | diff -u "$name.$suffix" -
    echo "$name passed"
done
python3 - <<'PY'
from pathlib import Path
import csv
old = list(csv.DictReader(Path("../round10/growth.csv").read_text().splitlines()))
new = list(csv.DictReader(Path("classify.csv").read_text().splitlines()))
jets = [list(map(int,l.split())) for l in Path("jets.txt").read_text().splitlines()[1:]]
assert len(old)==len(new)==13 and len(jets)==15
for a,b,j in zip(old,new,jets):
    assert a['y']==b['y']==str(j[0])
    assert a['paths']==str(j[1])
    assert a['unit_paths']==b['units']==str(j[2])
    assert a['records']==b['records'] and a['peak']==b['max_bucket']
    assert int(a['sum_squares'])==int(b['units'])+2*int(b['pairs'])
    assert int(b['pairs'])==j[3] and not j[4]
print('All prior collision totals reproduced.')
PY
if [[ "${1:-}" == "--lean" ]]; then bash verify-lean.sh; fi
