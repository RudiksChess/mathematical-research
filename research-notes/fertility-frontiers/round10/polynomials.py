"""Rational certificate and finite polynomial decoding tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd


def lower(x):
    """Floor of x^(-7/5) on a 10^-10 mesh, via fifth powers."""
    scale = 10**10
    a, b = 0, scale
    assert x > 1
    left, right = x.numerator**7, scale**5*x.denominator**7
    while b-a > 1:
        m = (a+b)//2
        if m**5*left <= right:
            a = m
        else:
            b = m
    assert a**5*left <= right < b**5*left
    return Q(a, scale)


indices = [k for k in range(2, 25) if k != 6]


def certificate():
    u = Q(1, 20)
    z = 1/(1-u)
    val = sum(lower((z/u+d*u*z*z)*z**s) for d in (0, 1)
              for s in range(97) if s >= d and (d or s != 1))
    for k in indices:
        base = sum(z**j for j in range(2, k+2))
        q = lower(base)
        val *= sum(q**j for j in range(5))
    assert val > Q(107, 100)
    print("step mass lower bound in millionths", int(val*10**6))


def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return tuple(r)


def divide(p, q):
    """Exact division by a monic polynomial, or None."""
    if len(q) > len(p):
        return None
    assert q[-1] == 1
    r = list(p)
    out = [0]*(len(p)-len(q)+1)
    for i in reversed(range(len(out))):
        a = out[i] = r[i+len(q)-1]
        if a:
            for j, b in enumerate(q):
                r[i+j] -= a*b
    return None if any(r) else tuple(out)


def block(k):
    return (0, 0)+(1,)*k


def lift(f):
    assert f[0] == 0
    return (0, 0)+tuple(sum(f[j:]) for j in range(1, len(f)))


base = lift(block(4))
six = (1, -1, 1)


def step(p, code):
    d, s, bag = code
    f = (0,)*(s-d)+p
    if d:
        f = mul(f, six)
    for k in bag:
        f = mul(f, block(k))
    out = lift(f)
    assert min(out) >= 0 and out[2]*out[3] > 0
    return out


def decode(q):
    f = (0,)+tuple(q[i]-q[i+1] for i in range(2, len(q)-1))+(q[-1],)
    bag = []
    for k in reversed(indices):
        while (r := divide(f, block(k))) is not None:
            bag.append(k)
            f = r
    r = divide(f, six)
    d = int(r is not None)
    if d:
        f = (0,)+r
    s = next(i for i, a in enumerate(f) if a)-2
    return f[s:], (d, s, tuple(reversed(bag)))


def data(p):
    return sum(p), sum(i*a for i, a in enumerate(p))


def check():
    codes = [(d, s, bag) for d, s, bag in product(range(2), range(5),
             [(), (2,), (3,), (2, 2), (4, 12), (12, 24)])
             if s >= d and (d or s != 1)]
    seen = set()
    for c, e in product(codes, repeat=2):
        p = step(base, c)
        q = step(p, e)
        assert decode(q) == (p, e) and decode(p) == (base, c)
        assert q not in seen
        seen.add(q)
    print("two-step round trips", len(seen))
    # Fixed four-step length with final fresh lift. Distinct histories
    # are distinct polynomials by the decoding theorem.
    short = [c for c in codes if not c[2]]
    groups = Counter()
    for path in product(short, repeat=4):
        p = base
        for code in path:
            p = step(p, code)
        p = step(p, (0, 0, ()))
        h, d = data(p)
        if gcd(h, d) != 1:
            continue
        key = (h, d % h)
        groups[key] += 1
    print("paths", len(short)**4, "units", sum(groups.values()),
          "distinct records", len(groups), "largest multiplicity", max(groups.values()))
    pairs = []
    for path in (((1, 1), (1, 1), (1, 2), (0, 8)), ((1, 1), (0, 14), (0, 14))):
        p = base
        for d, s in path:
            p = step(p, (d, s, ()))
        pairs.append(p)
    assert pairs[0] != pairs[1]
    assert list(map(data, pairs)) == [(27677, 232757), (27677, 398819)]
    for p in pairs:
        h, d = data(p)
        assert d % h == 11341 and gcd(h, d) == 1
    print("collision", list(map(data, pairs)), "common unit residue", 11341)


if __name__ == "__main__":
    certificate()
    check()
