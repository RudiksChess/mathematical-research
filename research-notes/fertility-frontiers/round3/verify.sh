#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 check_thirteen.py | diff -u thirteen-results.txt -
python3 check_prime.py | diff -u prime-results.txt -
python3 check_gap.py | diff -u gap-results.txt -
python3 checks.py | diff -u checks.tsv -
python3 shifted.py
python3 - <<'PY'
from math import comb, factorial, isqrt
from pathlib import Path
from check_thirteen import inverse
from shifted import complete, seed, count
from collections import Counter

w = complete(2,seed(1031))
assert len(w)==162 and set(Counter(w).values())=={2} and count(w)==1031
assert inverse(w,True)==1031
print('162-position uniform tortoise target verified by both inverse counts')
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
x = Path('diagonal-seven.txt').read_text().splitlines()
assert len(x)==7
for i,line in enumerate(x,1):
    n,total,*pairs = line.split()
    assert int(n)==i and int(total)==factorial(2*i-2)//2**(i-1)
    for pair in pairs:
        d,code=pair.split('=')
        a=tuple(map(int,code))
        assert len(a)==2*i and set(Counter(a).values())=={2}
        assert inverse(a,True)==inverse(a,False)==int(d) and not prime(int(d))
u=Path('middle-twelve.txt').read_text().splitlines()
assert len(u)==12
total=0
for j,line in enumerate(u):
    # A prefix of length j over r symbols contains d doubled letters.
    # The last symbol is either fresh or the former maximum if still single.
    expected=0
    for r in range((j+1)//2,j+1):
        d=j-r
        expected+=(comb(r,d)+(comb(r-1,d) if r else 0))*factorial(j)//2**d
    assert line==f'{j+1} {expected}'
    total+=expected
print('Table sizes and recorded witnesses checked for seven alphabets and',total,'middle candidates')
print('Run bash replay.sh for the exhaustive C++ searches.')
PY
