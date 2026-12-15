"""Directed certificate for the extended alphabet and finite decoding checks."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round10"))
from polynomials import base, block, divide, lift, mul, six


def J(k):
    return (0, 0)+(1,)*(k-1)+(0, 1)


ordinary = [k for k in range(2, 97) if k != 6]
doubled = list(range(3, 97))
labels = [(k, 0) for k in ordinary]+[(k, 1) for k in doubled]
primes = [p for p in range(2, 97) if all(p % i for i in range(2, p))]
tilt2, tilt3 = Q(81, 100), Q(96, 100)


def interval(x):
    """Consecutive multiples of 10^-10 bracketing x^(-61/40)."""
    scale = 10**10
    assert x > 1
    A = x.numerator**61
    target = scale**40*x.denominator**61
    a, b = 0, scale
    while b-a > 1:
        m = (a+b)//2
        if m**40*A <= target:
            a = m
        else:
            b = m
    assert a**40*A <= target < b**40*A
    return Q(a, scale), Q(b, scale)


def order(k, d, p):
    for i in range(k+1):
        c = comb(k, i+1)+(d*comb(k-1, i-1) if i else 0)
        if c % p:
            return i
    raise AssertionError("No nonzero coefficient")


def slow_order(poly, p):
    h = poly
    i = 0
    while sum(h) % p == 0:
        q = []
        total = 0
        for x in reversed(h[1:]):
            total = (total+x) % p
            q.append(total)
        h = q[::-1]
        assert h
        i += 1
    return i


def certificate():
    z = Q(30, 29)
    Z = sum(interval((30*z+d*z*z/30)*z**s)[0]
            for s in range(129) for d in (0, 1) if s >= d and (d or s != 1))
    lo = dict.fromkeys(primes, 0)
    hi = dict.fromkeys(primes, 0)
    scale = 10**9
    max_degree = 129
    for k, d in labels:
        f = J(k) if d else block(k)
        max_degree += 6*(len(f)-1)
        e = {p: order(k, d, p) for p in primes}
        for p in primes:
            assert e[p] == slow_order(f, p)
        w = sum(c*z**i for i, c in enumerate(f))
        a, b = interval(w)
        t = tilt2**e[2]*tilt3**e[3]
        A = [(a*t)**j for j in range(7)]
        B = [(b*t)**j for j in range(7)]
        Z *= sum(A)
        m = int(scale*sum(j*c for j, c in enumerate(A))/sum(B))
        M = 1+int(scale*sum(j*c for j, c in enumerate(B))/sum(A))
        for p in primes:
            lo[p] += e[p]*m
            hi[p] += e[p]*M
    assert max_degree <= 120000
    assert Z > Q(796, 1000)
    assert lo[2] > scale*Q(93, 100) and hi[2] < scale*Q(94, 100)
    assert lo[3] > scale*Q(90, 100) and hi[3] < scale*Q(91, 100)
    assert max(hi[p] for p in primes if p > 3) < scale*Q(65, 100)
    assert Q(796, 1000)**100 > tilt2**93*tilt3**90
    print("step multiplier maximum degree", max_degree)
    print("normalizer exceeds", str(int(Z*10**8))+"/100000000")
    print("prime and bounds for mean order, units of 10^-9")
    for p in primes:
        print(p, lo[p], hi[p])
    print("verified order formulas", len(labels)*len(primes))
    print("positive entropy gap at 61/40")


def step(f, s, d, bag):
    g = (0,)*(s-d)+f
    if d:
        g = mul(g, six)
    for k, b in bag:
        g = mul(g, J(k) if b else block(k))
    out = lift(g)
    assert out[2]*out[3] > 0 and min(out) >= 0
    return out


def decode(q):
    f = (0,)+tuple(q[i]-q[i+1] for i in range(2, len(q)-1))+(q[-1],)
    bag = []
    for k, b in reversed(labels):
        while (r := divide(f, J(k) if b else block(k))) is not None:
            bag.append((k, b))
            f = r
    r = divide(f, six)
    d = int(r is not None)
    if d:
        f = (0,)+r
    s = next(i for i, a in enumerate(f) if a)-2
    return f[s:], s, d, sorted(bag)


def diagnostics():
    # J_6 shares a primitive fourth root with B_4. Read J first.
    seed = step(base, 2, 1, [(6, 1), (4, 0)])
    count = 0
    for label in labels:
        for s, d in ((0, 0), (1, 1), (9, 1)):
            bag = [label, (4, 0), (6, 1), (3, 1)]
            assert decode(step(seed, s, d, bag)) == (seed, s, d, sorted(bag))
            count += 1
    print("decoding diagnostics", count)


if __name__ == "__main__":
    certificate()
    diagnostics()
