"""Construct and test equal-weight permutation choices. Python 3.9+.

Use smaller powers than the deliberately loose proof bounds, retaining every
valuation and precision inequality needed in the proof. Each object records a
truncated weak-cut series and the exact weight of its permutation construction.
"""
from collections import deque
from functools import lru_cache
from itertools import accumulate
from math import comb, gcd, prod
from random import Random

if not __debug__:
    raise SystemExit("Assertions required")


def factor(m):
    out = {}
    q = 2
    while m > 1:
        while m % q == 0:
            out[q] = out.get(q, 0) + 1
            m //= q
        q += 1
    return out


class Jet:
    def __init__(self, m, w, c):
        self.m, self.w = m, w
        self.c = tuple(x % m for x in c)

    def __mul__(self, rhs):
        assert self.m == rhs.m
        n = min(len(self.c), len(rhs.c))
        out = [0]*n
        for i, a in enumerate(self.c[:n]):
            if a:
                for j, b in enumerate(rhs.c[:n-i]):
                    out[i+j] += a*b
        return Jet(self.m, self.w+rhs.w, out)

    def lift(self):
        return Jet(self.m, self.w+1, accumulate(self.c[1:]))

    def twice(self):
        return self.lift().lift()

    def cut(self, k):
        assert len(self.c) > k
        return Jet(self.m, self.w, self.c[:k+1])


@lru_cache(maxsize=2048)
def z(m, k, w):
    assert w >= 0 and w % 2 == 0
    c = [comb(w+i-1, i) for i in range(k+1)] if w else [1]+[0]*k
    return Jet(m, w, c)


def quadratic(r, f):
    a, b, c = r.c[:3]
    return (f*(f+3)//2*a + (f+1)*b + c) % r.m


def pad(r):
    for f in range(2, 2*r.m+1, 2):
        if gcd(quadratic(r, f), r.m) == 1:
            return z(r.m, len(r.c)-1, f)
    raise AssertionError("No pad")


def signature(a, b, p, t, h, k):
    assert gcd(a.c[0]*b.c[0], a.m) == 1
    assert min(len(a.c), len(b.c)) > k >= h
    part = a.m
    while part % p == 0:
        part //= p
    for i, (x, y) in enumerate(zip(a.c[:k+1], b.c)):
        assert (x-y) % part == 0
        assert (x-y) % p**(t-1+(i < h)) == 0
        if i == h:
            assert (x-y) % p**t != 0


def base(m, k, p, t):
    factors = factor(m)
    r = len(factors)
    b = {}
    for q, e in factors.items():
        b[q] = q**(e+1)
        while b[q] < 8:
            b[q] *= q
    h = b[p]
    while True:
        H = h+(r-1)*(b[p]-4)
        K = H+k+10*r+10
        if p*h > K and h > k+4:
            break
        h *= p
    pairs = []
    for q, e in factors.items():
        n = (1 if 2 in factors else 2)*prod(b[l] for l in factors if l != q)
        if q == p:
            n *= h*p**(t-1)
        else:
            f = 1
            while f <= K:
                f *= q
            n *= f*q**(e-1)
        pairs.append((z(m, K, n), z(m, K, 0)))
    a, b = pairs.pop()
    while pairs:
        x, y = pairs.pop()
        f = pad(a*x)
        a, b = ((f*a*x).twice()*(f*b*y).twice(),
                (f*a*y).twice()*(f*b*x).twice())
        assert a.w == b.w
    signature(a, b, p, t, H, H+k+4)
    return a, b, H


def odd_flip(b, p):
    m = b.m
    other = prod(q for q in factor(m) if q not in (2, p))
    assert p > 2
    for f in range(2, 4*m+1, 2):
        if gcd(quadratic(b, f), m) != 1:
            continue
        s = (f+b.c[1]*pow(b.c[0], -1, p)) % p
        if p > 3 and (1-s*s-3*s)*(2*s+3) % p == 0:
            continue
        for g in range(f+4*other, f+4*other*(p**2+1), 4*other):
            if p == 3:
                if (g-f) % 9 != 3:
                    continue
            elif (g+f+3+2*b.c[1]*pow(b.c[0], -1, p)) % p:
                continue
            assert gcd(quadratic(b, g), m) == 1
            return z(m, len(b.c)-1, f), z(m, len(b.c)-1, g)
    raise AssertionError("No odd flip")


def even_flip(b):
    d = m = b.m
    while d % 2 == 0:
        d //= 2
    K = len(b.c)-1
    order = 4*(1 << ((K+2).bit_length()-1))
    x = 1
    while (x+1) % (d*d):
        x += order
    y = order-6
    while (y+2) % (d*d):
        y += order
    P = z(m, K, y)*(z(m, K+1, 2*x)*z(m, K+2, 2).lift()).lift()
    assert tuple(c % 4 for c in P.c) == (1, 0, 0, 2, 2)+(0,)*(K-4)
    assert (P.c[0]-1) % d == P.c[1] % d == P.c[2] % d == 0
    f = pad(b)
    return f, f*P


def switch(m, k, p, digit, j):
    t = digit-int(p == 2 and j % 2 == 1)
    a, b, h = base(m, k, p, t)
    if (h-j) % 2:
        f, g = even_flip(b) if p == 2 else odd_flip(b, p)
        a, b = (f*a).twice()*(g*b).twice(), (f*b).twice()*(g*a).twice()
        h -= 1
        assert a.w == b.w
    signature(a, b, p, digit, h, h+k)
    a, b = a.cut(h+k)*z(m, h+k, 2), b.cut(h+k)*z(m, h+k, 2)
    while h > j:
        f = pad(b)
        a, b = (a*f).twice(), (b*f).twice()
        h -= 2
        assert gcd(a.c[0]*b.c[0], m) == 1
    if a.w != b.w:
        assert a.w > b.w
        b = b*z(m, k, a.w-b.w)
    a, b = a.cut(k), b.cut(k)
    assert a.w == b.w and a.w % 2 == 0
    signature(a, b, p, digit, j, k)
    return a, b


def normalizers(m, k):
    out = {1: z(m, k, 2)}
    todo = deque([1])
    while todo:
        v = todo.popleft()
        for x in range(1, m+1):
            w = v*x*(2*x+3) % m
            if gcd(m, w) == 1 and w not in out:
                out[w] = out[v]*z(m, k+2, 2*x).twice()
                assert out[w].c[0] == w
                todo.append(w)
    assert set(out) == {x for x in range(m) if gcd(x, m) == 1}
    wt = max(r.w for r in out.values())
    return {v: r*z(m, k, wt-r.w) for v, r in out.items()}


def trial(m, k):
    choices = []
    for p, e in factor(m).items():
        for digit in range(1, e+1):
            for j in range(k+1):
                if digit == 1 and (not j or (p == 2 and j % 2)):
                    continue
                a, b = switch(m, k, p, digit, j)
                choices.append((p, digit, j, a, b))
    norms = normalizers(m, k)
    suffix = [z(m, k, 0)]
    for p, _, _, _, b in reversed(choices):
        suffix.append(suffix[-1]*prod([b]*(p-1), start=z(m, k, 0)))
    rng = Random(m)
    for extra in range(12):
        target = [rng.choice(tuple(norms))]
        for i in range(1, k+1):
            x = rng.randrange(m)
            target.append(x if m % 2 or i % 2 == 0 else x-x % 2)
        norm = norms[target[0]*pow(suffix[-1].c[0], -1, m) % m]
        prefix = norm*z(m, k, 2*extra)
        for i, (p, digit, j, a, b) in enumerate(choices):
            options = []
            for count in range(p):
                cur = prod([a]*count+[b]*(p-1-count), start=prefix)
                cand = cur*suffix[-2-i]
                if (cand.c[j]-target[j]) % p**digit == 0:
                    options.append(cur)
            assert len(options) == 1
            prefix = options[0]
        assert prefix.c == tuple(target)
        assert prefix.w == suffix[-1].w+norm.w+2*extra
    print("Modulus", m, "degree", k, "choices", len(choices),
          "initial weight", suffix[-1].w+norm.w, "unit jets checked", extra+1)


if __name__ == "__main__":
    for m in range(2, 151):
        normalizers(m, 0)
    print("All units generated at every modulus from 2 through 150")
    for m in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 24, 25, 27, 30, 42, 60):
        trial(m, 5)
