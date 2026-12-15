"""Checks for the sparse pool and the last modulus selection."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod

s = F(809, 10000)
a = 6150
Y = 14770
nu = F(1, 10000)
xi = F(1, 10**6)
assert 9 * xi < nu and F(a, Y) + nu < F(5, 12)
assert 4 * F(136, 10**8) < s / Y and 2 * a + 2 * s < Y
assert F(2204, Y) > F(14, 100)
print("Classical zero-density gap after height exponent:", F(5, 12) - F(a, Y) - nu)
print("Row margin:", s / (4 * Y) - F(136, 10**8))
cases = 0
for y, pool in [
    (10, (11, 13, 17, 19)),
    (30, (31, 37, 41, 43, 47, 53, 59)),
    (100, (101, 137, 157, 173, 197)),
]:
    for r in range(1, 4):
        N = len(pool)
        choices = list(combinations(pool, r))
        mass = sum(F(1, prod(I)) for I in choices)
        assert mass >= F(N, 2 * r * y) ** r
        for j in range(1, r + 1):
            for P in combinations(pool, j):
                prob = sum(F(1, prod(I)) for I in choices if set(P) <= set(I)) / mass
                assert prob <= F(2 * r, N - r) ** j
                cases += 1
print("Exact containment tests:", cases)
H = 3


def records(I):
    A = prod(I)
    return [
        sum(A // p * u for p, u in zip(I, S)) % A
        for S in product(range(1, H + 1), repeat=len(I))
    ]


total = 0
for I, J in product(combinations((11, 13, 17, 19), 2), repeat=2):
    g = gcd(prod(I), prod(J))
    for q, r in product((23, 29, 31), repeat=2):
        hits = sum((q * a - r * b) % g == 0 for a, b in product(records(I), records(J)))
        assert hits <= H ** (4 - len(set(I) & set(J)))
        total += 1
print("CRT assignment tests:", total)
