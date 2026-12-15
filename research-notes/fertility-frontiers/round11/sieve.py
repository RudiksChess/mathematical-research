"""Integer certificate for Section 5 and finite diagnostics for Sections 1-4."""
from fractions import Fraction
from itertools import product
from math import comb, gcd
from random import Random


def certificate():
    u = Fraction(1, 16)
    z = 1/(1-u)
    scale = 10**8
    target = scale**250
    total = 0
    for d in (0, 1):
        w = z/u+d*u*z*z
        a = w.numerator**287
        b = w.denominator**287 * target
        zn, zd = z.numerator**287, z.denominator**287
        for s in range(97):
            if (d and s) or (not d and s != 1):
                lo, hi = 0, scale
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    if a*mid**250 <= b:
                        lo = mid
                    else:
                        hi = mid
                total += lo
            a *= zn
            b *= zd
    assert total*10000 > scale*10008
    print(f"sum of weights to -287/250 >= {total}/{scale}")


def mul(f, g):
    h = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h


def power(f, k):
    h = [1]
    for _ in range(k):
        h = mul(h, f)
    return h


def step(f, s, d):
    h = [0]*(s-d)+(mul([1, -1, 1], f) if d else list(f))
    q = [0]*(len(h)+1)
    v = 0
    for j in range(len(h)-1, 0, -1):
        v += h[j]
        q[j+1] = v
    assert q[2] == sum(f) and min(q) == 0 and q[-1] == 1
    return q


def data(f):
    b = sum(f)
    d = sum(j*a for j, a in enumerate(f))
    e = sum(comb(j+1, 2)*a for j, a in enumerate(f))
    return b, d, e


def valuation(f, p):
    h = [v % p for v in f]
    r = 0
    while sum(h) % p == 0:
        q = []
        v = 0
        for c in reversed(h[1:]):
            v = (c+v) % p
            q.append(v)
        h = list(reversed(q))
        r += 1
        assert h
    return r


def diagnostic():
    rng = Random(7)
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    counts = [0, 0, 0]
    alphabet = [(0, 0), (1, 1), (2, 0), (2, 1)]
    for path in product(alphabet, repeat=5):
        f = [0, 0, 1, 1]
        for s, d in path:
            h, u, _ = data(f)
            g = step(f, s, d)
            assert sum(g) == u+s*h
            for p in primes:
                e = valuation(f, p)
                if e:
                    assert valuation(g, p) == e-1
                counts[0] = max(counts[0], e)
            f = g
        # Test every prime dividing H by trial factorization.
        rem = sum(f)
        factors = []
        q = 2
        while q*q <= rem:
            if rem % q == 0:
                factors.append(q)
                while rem % q == 0:
                    rem //= q
            q += 1
        if rem > 1:
            factors.append(rem)
        k = max(valuation(f, p) for p in factors)
        counts[1] += k
        for _ in range(k):
            h, u, e = data(f)
            N = 2*h*e-u*(u+h)
            assert N > 0
            s = rng.randrange(2, 11)
            # Equivalent to the forbidden classes, without factoring N.
            m = N
            while gcd(m, h) != 1:
                m //= gcd(m, h)
            while gcd(m, u+s*h) != 1:
                s += 1
            f = step(f, s, 0)
            H, D, _ = data(f)
            assert 2*h*D == H*H + 3*h*H + N
        assert gcd(*data(f)[:2]) == 1
        counts[2] += 1
    print("largest observed starting order at tested primes", counts[0])
    print("restoration letters", counts[1], "completed paths", counts[2])


def long_jump():
    # Modulo 2, after s=62 the polynomial is z^66. The next s=62
    # produces order 127, then all-zero shifts produce jumps 255,511,1023.
    f = [0, 0, 1, 1]
    trace = []
    for i in range(898):
        s = 62 if i < 2 else 0
        trace.append(f)
        f = step(f, s, 0)
    k = valuation(f, 2)
    assert k == 1023
    J = k//200
    B = [0]*(98*J)+power([1, -1, 1], J)
    assert len(B) == 100*J+1
    for m in range(1, J+1):
        prefix = trace[-m]
        # Modulo 2 only the last input count is odd. This gives the
        # explicit numerator BR and prescribed order m-1 at infinity.
        assert all(sum(x) % 2 == 0 for x in trace[-m:-1])
        assert sum(trace[-1]) % 2 == 1
        num = mul(B[2*(m-1):], power([-1, 1], m-1))
        assert len(B)-len(num) == m-1
        bp = mul(B, prefix)
        coefficient = sum(comb(i, len(B))*a for i, a in enumerate(bp))
        assert coefficient > 0 and coefficient % 2 == 0
        # Check the whole reversed congruence via polynomial division.
        for i, x in enumerate(num):
            bp[i] -= x
        assert valuation(bp, 2) >= k
    print("order", k, "suffix lengths checked", J)


if __name__ == "__main__":
    certificate()
    diagnostic()
    long_jump()
