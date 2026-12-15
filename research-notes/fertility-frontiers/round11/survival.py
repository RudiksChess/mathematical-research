"""Directed bounds for survival.md and exact small modular checks. Python 3.9+."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round10"))
from polynomials import base, step


def interval(x, exponent=Q(7, 5)):
    scale = 10**10
    p, q = exponent.numerator, exponent.denominator
    a, b = 0, scale
    assert x > 1
    A, B = x.numerator**p, scale**q*x.denominator**p
    while b-a > 1:
        m = (a+b)//2
        if m**q*A <= B:
            a = m
        else:
            b = m
    assert a**q*A <= B < b**q*A
    return Q(a, scale), Q(b, scale)


def order(k, p):
    # Order of B_k at z = 1 in characteristic p.
    r = 1
    while k % (r*p) == 0:
        r *= p
    return r-1


def weights():
    z = Q(20, 19)
    shifts = [(20*z+d*z*z/20)*z**s for s in range(97)
              for d in range(2) if s >= d and (d or s != 1)]
    assert sum(interval(w, Q(57, 50))[0] for w in shifts) > Q(102, 100)
    Z = sum(interval(w)[0] for w in shifts)
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    lo = dict.fromkeys(primes, Q(0))
    hi = lo.copy()
    for k in range(2, 25):
        if k == 6:
            continue
        a, b = interval(sum(z**j for j in range(2, k+2)))
        tilt = Q(9, 10)**order(k, 2)
        lower = [(a*tilt)**j for j in range(5)]
        upper = [(b*tilt)**j for j in range(5)]
        Z *= sum(lower)
        for p in primes:
            lo[p] += order(k,p)*sum(j*x for j,x in enumerate(lower))/sum(upper)
            hi[p] += order(k,p)*sum(j*x for j,x in enumerate(upper))/sum(lower)
    assert Z > Q(95, 100) and Z**10 > Q(9, 10)**9
    assert Q(91, 100) < lo[2] <= hi[2] < Q(94, 100)
    assert all(0 <= lo[p] <= hi[p] < Q(81, 100) for p in primes[1:])
    print("Restricted step mass > 1.02")
    print("Tilted step mass > 0.95 and entropy slack positive")
    print("Mean orders (upper bounds in thousandths)",
          [(p, int(1000*hi[p])+1) for p in primes])


def valuation(poly, p):
    # Repeated exact division by z-1, starting with a monic polynomial.
    v = 0
    while sum(poly) % p == 0:
        r = []
        a = 0
        for x in reversed(poly[1:]):
            a = (a+x) % p
            r.append(a)
        poly = r[::-1]
        assert poly and poly[-1] == 1
        v += 1
    return v


def check():
    edges = inactive = changes = 0
    codes = [(d, s, bag) for d, s, bag in product(range(2), range(4),
             [(), (2,), (3,), (4,), (2, 2, 5), (8, 12)]) if s>=d and (d or s!=1)]
    for c, nxt in product(codes, repeat=2):
        f = step(base, c)
        g = step(f, nxt)
        for p in (2, 3, 5, 7, 11, 13):
            edges += 1
            v = valuation(f, p)
            e = sum(order(k,p) for k in nxt[2])
            r = valuation(g, p)
            if v+e:
                inactive += 1
                changes += r > v
                assert r == v+e-1
            assert (r >= 2) == (sum(g)%p == 0 and sum(j*x for j,x in enumerate(g))%p == 0)
    print("Modular transitions", edges, "inactive", inactive, "inactive increases", changes)
    assert 0 < changes < inactive < edges


if __name__ == "__main__":
    weights()
    check()
