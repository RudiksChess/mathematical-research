"""Measure the prime-class spread test on one bounded family of actual words."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions are required.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
                       "research-notes/fertility-frontiers/typical-quarter/frontiers"))
from mixed import census


def primes(n):
    flags = bytearray([1]) * (n+1)
    flags[:2] = bytes(2)
    for i in range(2, isqrt(n)+1):
        if flags[i]:
            flags[i*i::i] = bytes((n-i*i)//i+1)
    return flags


def report(H, records, flags):
    X = 32*H
    N = sum(flags[X+1:2*X+1])
    weights = Counter((h, r) for h, r, K in records)
    W = len(records)
    V = sum(w*w for w in weights.values())
    main = N*sum(F(w,h) for (h,r),w in weights.items())
    trial, hit = 0, Counter()
    moduli = set()
    for h,r,K in records:
        moduli.add(h)
        for p in range(X+1+(r-X-1)%h, 2*X+1, h):
            trial += 1
            if flags[p]:
                offset = K * pow(2*h, -1, p) % p
                hit[p,offset] += 1
    nonzero = sum(a!=0 for p,a in hit)
    # The prime-modulus inequality with spacing at least 1/(4H^2).
    assert H*(sum(hit.values())-main)**2 <= V*N*(X+4*H*H)
    eff = F(W*W,V)
    print(H, len(moduli), len(weights), W, max(weights.values()),
          f"{float(eff):.1f}", H**3//X, trial, f"{float(main):.2f}", sum(hit.values()), nonzero)


def run():
    top = 8192
    flags = primes(64*top)
    bins = defaultdict(set)
    for h, g, _, forks in census(2*top):
        if forks<2 or not flags[h] or h<=512:
            continue
        H = 1 << ((h-1).bit_length()-1)
        d = sum(i*x for i,x in enumerate(g))
        if gcd(h,d)!=1 or d+2*h>32*H:
            continue
        e = sum(i*(i+1)//2*x for i,x in enumerate(g))
        K = 2*h*e-d*(d+h)
        for s in (2,7):
            p = d+s*h
            es = e+s*d+s*(s+1)//2*h
            assert 2*es-p == 2*e-d+2*s*d+s*s*h
            assert (2*h*es-K) % p == 0
        bins[H].add((h,d%h,K))
    print("H moduli classes records max_weight effective H^3/X trials baseline hits distinct_nonzero")
    for H in sorted(bins):
        report(H,bins[H],flags)

if __name__=="__main__":
    run()
