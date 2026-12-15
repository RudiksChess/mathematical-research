#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 check_seven.py | diff -u seven-results.txt -
python3 check_eleven.py | diff -u eleven-results.txt -
python3 check_overlap_cut.py | diff -u overlap-cut-results.txt -
python3 check_skeleton.py | diff -u skeleton.txt -
python3 check_templates.py | diff -u templates.txt -
python3 profile.py | diff -u profile.tsv -
python3 order.py
python3 cube.py
python3 fourth.py
python3 sixth.py
# Allow for small differences between system math libraries.
python3 - <<'PY'
import math, subprocess, sys
from pathlib import Path
for name in ('critical', 'correction'):
    expected = Path(name+'.tsv').read_text().splitlines()
    actual = subprocess.check_output([sys.executable, name+'.py'], text=True).splitlines()
    assert len(expected) == len(actual)
    for a,b in zip(expected,actual):
        aa, bb = a.split('\t'), b.split('\t')
        assert len(aa) == len(bb)
        for x,y in zip(aa,bb):
            assert x==y or math.isclose(float(x),float(y),rel_tol=1e-7,abs_tol=2e-8), (a,b)
    print(name, len(actual)-1, 'rows checked')
PY
echo 'Round two checks passed.'
