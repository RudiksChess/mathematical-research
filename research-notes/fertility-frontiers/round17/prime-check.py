"""Finite arithmetic diagnostics for the two prime notes. Python 3.9+."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod


def lift(P, s):
    h = P[0]
    M = [
        sum(P[j] * comb(i - j + s - 1, i - j) for j in range(i + 1))
        for i in range(len(P))
    ]
    out = tuple(sum(M[1 : i + 1]) for i in range(1, len(P)))
    assert out[0] == s * h + P[1]
    if len(P) >= 3:
        assert 2 * h * out[1] == out[0] ** 2 + 3 * h * out[0] + det(P)
    return out


def det(P):
    b, d, e = P[:3]
    return 2 * b * e - d * (d + b)


def sieve(end):
    primes = bytearray([1]) * (end + 1)
    primes[0:2] = bytes(2)
    for p in range(2, isqrt(end) + 1):
        if primes[p]:
            primes[p * p :: p] = bytes((end - p * p) // p + 1)
    return primes


def transfer():
    # The common polynomial of word 12 is z^2+z^3 with z=(1-u)^(-1).
    seed = tuple(i + 1 + comb(i + 2, 2) for i in range(5))
    Y, Z = 500, 5
    inputs = [lift(seed, s) for s in range(2, 16)]
    assert len({F(det(P), P[0]) for P in inputs}) == len(inputs)
    survivors = {}
    for P in inputs:
        b, d = P[:2]
        assert gcd(b, d) == 1
        for q in range(Y + 1, 2 * Y + 1):
            if q < d + 2 * b or (q - d) % b or gcd(q, 2 * 3 * 5 * det(P)) > 1:
                continue
            Q = lift(P, (q - d) // b)
            assert Q[0] == q and gcd(q, Q[1]) == 1
            survivors[q, Q[1] % q] = (P, Q)
    pool = list(survivors.values())
    common = separate = 0
    for (P, Q), (A, B) in combinations(pool, 2):
        g = gcd(Q[0], B[0])
        if g == 1 or (Q[1] - B[1]) % g:
            continue
        assert g > Z
        if P != A:
            assert (A[0] * det(P) - P[0] * det(A)) % g == 0
            separate += 1
        else:
            assert g <= Y // P[0]
            common += 1
    z = 2_000_000
    primes = sieve(2 * z)
    counts = Counter()
    residues = {}
    for _, Q in pool:
        q, d, _ = Q
        for p in range(z + 1 + (d - z - 1) % q, 2 * z + 1, q):
            counts[p] += 1
            if not primes[p]:
                continue
            s = (p - d) // q
            assert s >= 2
            P = lift(Q, s)
            if P[1] % p == 0:
                assert det(Q) % p == 0
                continue
            key = p, P[1] % p
            if key in residues:
                B = residues[key]
                w = B[0] * det(Q) - Q[0] * det(B)
                assert w and w % p == 0
            residues[key] = Q
    observed = sum(counts.values())
    mean = sum(F(1, q) for q, _ in survivors)
    assert abs(observed - z * mean) <= len(pool)
    second = sum(v * v for v in counts.values())
    pred = F(0)
    for (a, u), (b, v) in product(survivors, repeat=2):
        g = gcd(a, b)
        if (u - v) % g == 0:
            pred += F(g, a * b)
    assert abs(second - z * pred) <= len(pool) ** 2
    print(
        "Common inputs",
        len(inputs),
        "rough first records",
        len(pool),
        "compatible noncoprime pairs same, different",
        common,
        separate,
    )
    print(
        "Integer first and second moment sums",
        observed,
        second,
        "distinct final prime records",
        len(residues),
    )


def products():
    pool = [5, 7, 11, 13, 17, 19, 23]
    H, r = 2, 3
    groups = list(combinations(pool, r))
    options = {p: {1, 2} for p in pool}
    checked = 0
    for I in groups:
        A = prod(I)
        total = F(0)
        for J in groups:
            B = prod(J)
            v = len(set(J) - set(I))
            # Exact density of the compatible CRT classes.
            choices = H ** (2 * v)
            for p in set(I) & set(J):
                choices *= len(
                    {(A // p) * x % p for x in options[p]}
                    & {(B // p) * x % p for x in options[p]}
                )
            assert choices <= H ** (r + v)
            total += F(choices, prod(set(I) | set(J)))
            checked += 1
        bound = F(H**r, A) * sum(
            F(r * len(pool) * H, min(pool)) ** i / factorial(i) ** 2
            for i in range(r + 1)
        )
        assert total <= bound
    print("Product pairs with exact common CRT densities", checked)


if __name__ == "__main__":
    transfer()
    products()
