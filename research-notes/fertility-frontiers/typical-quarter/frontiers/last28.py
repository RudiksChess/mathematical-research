"""Recheck the last 28 base units by modular inversion, without packed masks."""
from math import gcd, prod
from itertools import combinations
import cover_labels as pool

if not __debug__:
    raise SystemExit("Enable assertions")
P=pool.BASE
aux=pool.AUXILIARIES
pool.ui.PERIOD=P*prod(aux)
labels={a:set(ds) for a,ds in pool.ui.pool().items()}
xs=[
    585738242,
    1144746566,
    1328944634,
    1401570733,
    1733438351,
    2081528206,
    2083771798,
    2087700634,
    3225140194,
    4055913203,
    4167102677,
    4192285843,
    4278416749,
    4384523459,
    4432883261,
    5713846141,
    6040546637,
    6297644986,
    6688224002,
    7136997229,
    7966062677,
    7974122108,
    7982068882,
    8234359552,
    8552479171,
    9113044607,
    9605940244,
    9670422176,
]
assert len(xs)==len(set(xs))==28
assert all(0<x<P and gcd(x,P)==1 for x in xs)
base=sorted(h for h in labels if P%h==0)

def candidates(p):
    subset=base if p==1 else sorted(h for h in labels if P*p%h==0)
    for t in combinations(subset,4):
        Q=prod(t)
        if (P*p)%Q or (p!=1 and Q%p): continue
        if any(gcd(h,Q//h)!=1 for h in t): continue
        yield tuple((h,pow(Q//h,-1,h)) for h in t)
for p in (1,*aux):
    possible=[set() for _ in xs]
    checked=0
    for t in candidates(p):
        checked+=1
        fixed=[(h,k) for h,k in t if P%h==0]
        for i,x in enumerate(xs):
            if any(k*x%h not in labels[h] for h,k in fixed):continue
            assert p>1
            (h,k),=[(h,k) for h,k in t if P%h]
            for j in range(p):
                y=x+j*P
                if y%p and y*k%h in labels[h]:
                    possible[i].add(y%p)
    print('prime',p,'quartets',checked,'minimum and maximum number of lifts covered',min(map(len,possible)),max(map(len,possible)))
    if p>1:
        assert all((len(z)==p-1)==(p==47) for z in possible)
print('All 1288 final extensions verified by individual inversions')
