"""Run with python3 -B arithmetic.py using only the repository and stdlib."""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round8"))
from checks import count, words
from tree import weak


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def join(a, b):
    return tuple(t + max(b) for t in a) + b + (max(a) + max(b) + 1,)


def labels():
    left = {11, 13, 19}
    right = {23, 29, 31, 37}
    assert all(map(prime, left | right))
    pools = [{}, {}]
    for length in range(1, 8):
        for w in words(length):
            if not count(w, True) or not count(w, False):
                continue
            v = w + (max(w) + 1,)
            h, d, e = (weak(v, j) for j in range(3))
            if h in left | right and d % h:
                pools[int(h in right)].setdefault((h, d % h), (v, h, d, e))
    out = []
    for (v, h, d, e), (w, q, f, g) in product(*(p.values() for p in pools)):
        a = join(v, w)
        b, D, E = h*q, q*d+h*f, q*e+h*g+d*f
        assert (b, D, E) == tuple(weak(a, j) for j in range(3))
        N = 2*b*E-D*(D+b)
        assert N == q*q*(2*h*e-d*(d+h)) + h*h*(2*q*g-f*(f+q))
        assert gcd(N, b) == 1
        y = join((1,), a)
        z = y + (max(y) + 1,)
        n = D+2*b
        assert count(y, False) and count(z, True) == n
        assert weak(z, 1) == n + E+2*D+3*b
        out.append((b, D, E, N))
    assert len(set((b, D % b) for b, D, _, _ in out)) == len(out)
    print("pool sizes", *(len(p) for p in pools), "product labels", len(out))
    return out


def audit(X, data):
    M = sum(Fr(1, b) for b, *_ in data)
    hits = defaultdict(dict)
    offsets = Counter()
    for i, (b, D, E, N) in enumerate(data):
        assert X > D + b
        for n in range(X+1+(D-X-1) % b, 2*X+1, b):
            s = (n-D)//b
            a = (E+s*D+(s*(s+1)//2)*b) % n
            assert s >= 2 and (2*b*a-N) % n == 0
            hits[n][i] = a
            if a and prime(n) and b**5 > n**3:
                offsets[n, a] += 1

    total = sum(map(len, hits.values()))
    moment = sum(len(v)**2 for v in hits.values())
    disjoint = overlap = 0
    period = Fr(0)
    C = 0
    for i, j in product(range(len(data)), repeat=2):
        if i == j:
            continue
        b, D, _, N = data[i]
        c, F, _, P = data[j]
        g = gcd(b, c)
        if (D-F) % g:
            continue
        assert b != c
        r = D + b * (((F-D)//g * pow(b//g, -1, c//g)) % (c//g))
        step = b*c//g
        common = range(X+1+(r-X-1) % step, 2*X+1, step)
        delta = c*N-b*P
        assert delta
        if g == 1:
            assert step > X and len(common) <= 1
            disjoint += len(common)
            period += Fr(X, step)
        else:
            overlap += len(common)
        for n in common:
            a, a2 = hits[n][i], hits[n][j]
            assert a != a2 or delta % n == 0
            if gcd(n, 2*N*P) == 1:
                assert (a == a2) == (delta % n == 0)
                C += int(g == 1 and delta % n == 0)

    R = disjoint - period
    assert moment == total + overlap + disjoint
    assert sum((len(hits.get(n, ())) - M)**2 for n in range(X+1, 2*X+1)) == (
        R + period + total + overlap - 2*M*total + X*M*M)
    print("X", X, "hits", total, "overlap", overlap, "disjoint", disjoint,
          "R", R, "C", C, "distinct large-prefix prime offsets", len(offsets))


if __name__ == "__main__":
    alpha = Fr("0.05062")
    assert Fr("0.605")*alpha == Fr("0.0306251")
    assert Fr("0.908")*(1+alpha) < Fr("0.96")
    assert Fr("0.302")*alpha > Fr("0.015")
    assert Fr("0.605")+Fr("0.147")*8/3 == Fr("0.997")
    data = labels()
    for X in (9000, 12500, 20000, 35000):
        audit(X, data)
