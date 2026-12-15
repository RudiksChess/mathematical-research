"""Finite diagnostics for typical.md, independent of the asymptotic sieve."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from collections import defaultdict


def prime_factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def poly_product(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a*b
    return out


def lift(f, s):
    out = [0]*(len(f)+s+1)
    value = 0
    for i in range(len(f)-1, -s, -1):
        value += f[i] if i >= 0 else 0
        out[i+s+1] = value
    return out


def record(f):
    b = sum(f)
    d = sum(i*c for i, c in enumerate(f))
    e = sum(i*(i+1)//2*c for i, c in enumerate(f))
    return b, d, 2*b*e-d*(d+b)


def check_lifts():
    seeds = []
    for p in (5, 11, 13, 17, 19, 23):
        h = (p+1)//2
        f = lift([0]*(h-1)+[1,1], 0)
        b, d, _ = record(f)
        assert b == p and 4*d == p*p+6*p+1
        seeds.append(f)
    products = []
    for i in (1, 2):
        for group in combinations(seeds, i):
            f = [1]
            for g in group:
                f = poly_product(f, g)
            b, d, n = record(f)
            assert gcd(d, b) == 1 and n > 0
            products.append((b, d, n, f))
    # Add restricted ordinary and doubled prefixes to exercise real collisions.
    seen = {(b, d % b) for b, d, _, _ in products}
    for k in range(2, 17):
        first = [0, 0]+[1]*k
        for g in [first]+([first[:-1]+[0, 1]] if k >= 3 else []):
            for s in range(13):
                for mode in (0, 1):
                    if (s == 1 and mode == 0) or s < mode:
                        continue
                    f = lift(g, s)
                    if mode:
                        f.append(0)
                        for i, x in enumerate(g):
                            f[s+i+1] -= x
                            f[s+i+2] += x
                    b, d, n = record(f)
                    if gcd(b, d) == 1 and (b, d % b) not in seen:
                        seen.add((b, d % b))
                        products.append((b, d, n, f))
    buckets = defaultdict(list)
    count = 0
    for b, d, n, f in products:
        for s in range(2, 102):
            q, a, _ = record(lift(f, s))
            assert q == d+s*b
            assert 2*b*a == q*q+3*b*q+n
            count += 1
            if q % 2 and gcd(q, n) == 1:
                assert gcd(q, a) == 1
                buckets[q, a % q].append((b, n))
    hits = 0
    for (q, _), bag in buckets.items():
        for (b, n), (c, m) in combinations(bag, 2):
            r = c*n-b*m
            assert r and r % q == 0
            hits += 1
    assert hits
    print("lift identities", count, "unit records", len(buckets),
          "equal pairs tested", hits)


def check_aggregation():
    # Deliberately dense synthetic unit labels to force product collisions.
    labels = [(b, d) for b in (5, 7, 11, 13, 35, 55, 65, 77, 91, 143)
              for d in range(1, b) if gcd(d, b) == 1]
    classes = defaultdict(int)
    for (b, d), (c, e) in combinations(labels, 2):
        if gcd(b, c) == 1:
            classes[b*c, (c*d+b*e) % (b*c)] += 1
    for (a, d), m in classes.items():
        assert m <= 2**len(list(prime_factors(a)))
        assert gcd(d, a) == 1
    assert max(classes.values()) > 1
    print("product classes", len(classes), "multiplicity", max(classes.values()))
    # Every g tested divides at least one pair of product counts.
    qs = [n for n in range(10000, 20001) if list(prime_factors(n)) == [n]]
    checks = 0
    for g in sorted(set(a for a, _ in classes)):
        mass = defaultdict(Fraction)
        for q in qs:
            mass[q % g] += Fraction(1, q)
        assert max(mass.values()) <= Fraction(2, g)
        checks += 1
    print("auxiliary reciprocal bounds", checks)


if __name__ == "__main__":
    check_lifts()
    check_aggregation()
