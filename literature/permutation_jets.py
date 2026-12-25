"""Checks for the parity criterion on positive permutations. Python 3.9+."""
from collections import Counter
from itertools import permutations, product
from math import comb, gcd
from random import Random

if not __debug__:
    raise SystemExit("Assertions required")


def multiply(p, q, m):
    result = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                result[i+j] += x*y
    return tuple(x % m for x in result)


def lift(p, m):
    # In the variable z, L(z^a) = z^2+...+z^(a+1).
    out = []
    s = 0
    for x in p[:0:-1]:
        s += x
        out.append(s % m)
    return (0, 0)+tuple(reversed(out))


def expand(p, k, m):
    assert not p[0]
    return tuple(sum(x*comb(i+j-1, j) for i, x in enumerate(p[1:], 1)) % m
                 for j in range(k+1))


def allowed(c, odd):
    if odd:
        return all(x % 2 == 0 for x in c[1::2])
    return c[0] % 2 == 0 and all((a-b) % 2 == 0 for a, b in zip(c[1::2], c[2::2]))


def generated(m, n):
    sets = [set(), {(0, 0, 1)}]
    yield sets[1]
    for i in range(2, n+1):
        s = {lift(p, m) for p in sets[-1]}
        for j in range(1, (i-1)//2+1):
            s.update(multiply(p, q, m) for p in sets[j] for q in sets[i-j-1])
        sets.append(s)
        yield s


def stack(w):
    if len(w) < 2:
        return w
    i = w.index(max(w))
    return stack(w[:i])+stack(w[i+1:])+(w[i],)


def direct():
    # Forward enumeration, then cuts by endpoint recursion including empty slots.
    k = 6
    m = 10**12
    histogram = [Counter({(): 1})]
    for n, polynomials in enumerate(generated(m, 7), 1):
        histogram.append(Counter(stack(w) for w in permutations(range(n))))
        actual = set()
        for w in permutations(range(n)):
            factors = {}
            for i in range(n+1):
                for j in range(i, n+1):
                    labels = sorted(w[i:j])
                    s = tuple(labels.index(x) for x in w[i:j])
                    factors[i, j] = histogram[j-i][s]
            dp = [1]+[0]*n
            c = []
            for _ in range(k+1):
                dp = [sum(dp[i]*factors[i, j] for i in range(j+1)) for j in range(n+1)]
                c.append(dp[n])
            assert allowed(c, n % 2)
            if c[0]:
                actual.add(tuple(c))
        attained = {expand(p, k, m) for p in polynomials}
        assert attained <= actual
        print("Direct length", n, "positive jets", len(actual), "constructed", len(attained))


def fixed_lengths():
    # Exact finite examples, without assuming the grammar exhausts all words.
    bounds = {(2, 8): (14, 19), (3, 3): (12, 13), (4, 4): (16, 21),
              (6, 2): (12, 15), (8, 2): (14, 17), (12, 2): (16, 19)}
    for m in (2, 3, 4, 6, 8, 12):
        k = next(k for a, k in bounds if a == m)
        ns = bounds[m, k]
        for n, polynomials in enumerate(generated(m, max(ns)), 1):
            if n not in ns:
                continue
            image = {expand(p, k, m) for p in polynomials}
            target = {c for c in product(range(m), repeat=k+1)
                      if m % 2 or allowed(c, n % 2)}
            assert image == target
            print("Modulus", m, "degree", k, "length", n, "all allowed jets", len(image))


def checks():
    m = 4
    x = (0, 0, 1)
    p = multiply(x, x, m)
    for _ in range(4):
        p = lift(p, m)
    q = lift(multiply(x, lift(x, m), m), m)
    assert p == (0, 0, 0, 0, 2, 0, 2, 0, 1)
    assert q == (0, 0, 2, 2, 2, 2, 1)
    # L^2(f) = z^2(D^2 f + f_1). Compare by cross multiplication.
    rng = Random(129)
    for a in range(1, 8):
        m = 2**(a+1)
        for _ in range(100):
            f = [rng.randrange(m) for i in range(14)]
            for i in range(1, 14, 2):
                f[i] -= f[i] % 2
            f[0] |= 1
            f[2] |= 1
            v = [rng.randrange(2) for i in range(14)]
            w = [1+2**a*v[0]]+[2**a*t for t in v[1:]]
            def two_lifts(t):
                # Only compare through degree 11.
                return tuple(sum(sum(t[1:j+2]) for j in range(1, i+2)) % m
                             for i in range(12))
            numerator = two_lifts(multiply(f, w, m))
            denominator = multiply(two_lifts(f), w, m)[:12]
            psi = f[2:]
            delta = v[2:]
            delta[0] ^= v[1]
            left = multiply(tuple(x-y for x, y in zip(numerator, denominator)), psi, m)
            right = multiply(denominator, [2**a*y for y in delta], m)
            assert left[:12] == right[:12]
    print("Two seed polynomials and 700 tangent identities checked")
    for d in (3, 5, 9, 15, 25, 27, 45):
        for j in range(1, 18):
            r = 1
            for i in range(1, j):
                r = r*i//gcd(r, i)
            while r % 2 == 0:
                r //= 2
            n = d*r*(2*j+j%2)
            assert n > j and n % 2 == j % 2
            assert all(comb(n, i) % d == 0 for i in range(1, j))
    print("Odd-side binomial cancellations checked for 119 parameter choices")


if __name__ == "__main__":
    checks()
    direct()
    fixed_lengths()
