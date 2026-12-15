"""Finite part of skew.md. Uses integer arithmetic and exact fractions only."""

from collections import Counter
from fractions import Fraction as F


def lift(p, s, d):
    """Exponents with multiplicity after a lift."""
    return [i for j in p for i in (*range(2, j + s + 1), j + s + 1 + d)]


def modes(s):
    return [d for d in (0, 1) if s >= 0 and s != 1 - d]


def moments(p):
    a = len(p)
    b = sum(p)
    h = [a * j - b for j in p]
    return (F(b, a), *(F(sum(i**k for i in h), a ** (k + 1)) for k in (2, 3, 4)))


def predict(p, s, d):
    mu, v, t, w = moments(p)
    r = mu + s
    V = v + 2 * d
    W = w + d * (12 * v + 2)
    B = r - V / r
    return (
        (r + 3 + V / r) / 2,
        (r * r - 1) / 12 + V / 2 + t / (3 * r) - V * V / (4 * r * r),
        (B * B * V + 2 * B * t + W - V * V) / (4 * r),
    )


def fourth_bound(p, s, d, q):
    mu, v, t, w = moments(p)
    r = mu + s
    V = v + 2 * d
    W = w + d * (12 * v + 2)
    L = sum((j - mu) ** 5 for j in p) / len(p) + 20 * d * t
    bound = r**4 / 80 + r * r * V / 4 + r * t / 2 + W / 2 + L / (5 * r)
    actual = moments(q)[3]
    assert actual <= bound <= r**4 / 80 + 41 * r * r * mu * mu


def invariant(p):
    return len(p) * sum(j * j for j in p) - sum(p) ** 2


def check_small(q):
    c = len(q)
    ncases = 0
    for x in range(c + 1, 28):
        for e in (0, 1):
            p = lift([0], x, e)
            for s in range(110):
                u, rem = divmod(sum(p) + s * x - sum(q), c)
                if rem:
                    continue
                for d in modes(s):
                    for i in modes(u):
                        a, b = lift(p, s, d), lift(q, u, i)
                        assert len(a) == len(b)
                        assert invariant(a) != invariant(b), (p, s, d, q, u, i)
                        ncases += 1
    return ncases


def walk(p, depth, bound):
    for s in range(1 + (bound - sum(p)) // len(p)):
        for d in modes(s):
            q = lift(p, s, d)
            assert moments(q)[:3] == predict(p, s, d)
            fourth_bound(p, s, d, q)
            yield q, depth + 1
            yield from walk(q, depth + 1, bound)


def main():
    counts = Counter()
    small = []
    large = []
    cases = 0
    for x in range(2, 200):
        for d in range(1 + (x >= 3)):
            p = lift([0], x, d)
            assert moments(p)[:3] == predict([0], x, d)
            for q, depth in walk(p, 1, 199):
                c = len(q)
                counts[depth] += 1
                _mu, v, t, w = moments(q)
                A = v + 2 + 4 * t / (c + 4) + 4 * (w + 12 * v + 2) / (c + 4) ** 2
                if c <= 25:
                    small.append((A / c, c))
                    assert A < c, (c, q, A)
                    cases += check_small(q)
                else:
                    large.append((27 * A / c**2, c))
                    assert 27 * A < c**2, (c, q, A)
    assert (
        F(1, 75)
        + F(136, 100 * 400)
        + F(44, 8000)
        + F(4, 3125)
        + F(227, 400**2)
        + F(8, 400**4)
    ) < F(26, 1000)
    assert F(1, 3) + F(28, 3 * 400) + F(8, 400**2) < F(36, 100)
    print("Fourth-moment upper bounds checked:", sum(counts.values()))
    print("Long parents by depth:", sorted(counts.items()))
    print("c <= 25. Maximum (A/c, c):", max(small))
    print("26 <= c <= 199. Maximum (27A/c^2, c):", max(large))
    print("Equal-count pairs tested with c <= 25:", cases)
    print("Equal variances in that test: 0")


if __name__ == "__main__":
    main()
