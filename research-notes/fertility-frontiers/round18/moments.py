"""Check centered exponents, permutation counts and subtraction on small sets."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial


def counts(S, p, r):
    hist = Counter([1])
    for _ in range(r):
        nxt = Counter()
        for x, m in hist.items():
            for s in S:
                nxt[x * s % p] += m
        hist = nxt
    assert sum(hist.values()) == len(S) ** r
    return hist


def lower(r, t):
    a = r // 2
    b = r - a
    forced = (
        factorial(a)
        * factorial(b)
        * sum(comb(a, j) * comb(b, j) for j in range(t, a + 1))
    )
    assert forced == sum(
        sum(i < a for i in perm[:b]) >= t for perm in permutations(range(r))
    )
    loss = 2 * comb(a, t) * comb(b, t) * factorial(t)
    return forced, loss


for r, t in ((4, 1), (5, 1), (6, 2)):
    h = 2 * r
    eta = F(45 - 12 * r, 65)
    delta = (1 - eta) / r
    assert (r - t) * delta < 1 and (r - t + 1) * delta >= 1
    assert eta == 2 * h * F(3, 10) - (h - 1) * F(9, 13)
    assert F(3 - r, 5) == 2 * h * F(1, 4) - (h - 1) * F(3, 5)
    assert 1 + delta > 1 + F(12, 65) > F(263, 229)
    c, loss = lower(r, t)
    tests = 0
    for p in [7, 11, 13]:
        for n in range(r, p):
            for S in combinations(range(1, p), n):
                col = sum(m * m for m in counts(S, p, r).values())
                assert (p - 1) * col - n ** (2 * r) >= (p - 1) * c * comb(
                    n, r
                ) * factorial(r) - loss * n ** (2 * r - t)
                tests += 1
    print("r", r, "support", delta, "forced", c, "checks", tests)
