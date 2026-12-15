#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
clang++ -std=c++17 -O3 -fsanitize=unsigned-integer-overflow -fno-sanitize-recover=all growth.cpp -o "$tmp/growth"
"$tmp/growth" | diff -u growth.csv -
python3 - <<'PY'
import csv
from pathlib import Path
exec(Path("testable.md").read_text().split('```python')[1].split('```')[0])
rows=list(csv.DictReader(Path('growth.csv').read_text().splitlines()))
old=Path('residues.txt').read_text().splitlines()[4:]
assert len(rows)==13 and len(old)==10
for r,row in zip(rows,old):
    assert row.split()==[r[k] if k not in ('W','W_pr') else '%.5f'%float(r[k]) for k in ('y','records','W','prime_records','W_pr','prime_max')]
print("Path bound, 13 rows and all 10 prior checkpoints verified")
PY
