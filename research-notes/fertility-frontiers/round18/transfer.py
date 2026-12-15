"""Exact checks for the auxiliary-overlap bound and both transfer recurrences."""

from fractions import Fraction as F
from math import gcd, lcm


def units(n):
    return [i for i in range(n) if gcd(i, n) == 1]


def check_overlap():
    # Integer weights L/b. The common normalizer is the sum of all weights.
    counts = range(13, 25)
    L = lcm(*counts)
    records = [
        (b, d, L // b) for b in counts for d in units(b) if (d * d + b + d) % 7 < 4
    ]
    checks = 0
    for g in range(1, 25):
        classes = units(g)
        records_g = [(b, d % g, w) for b, d, w in records if b % g == 0]
        mass = {v: sum(w for b, d, w in records_g if d == v) for v in classes}
        # Counts of compatible pairs, with independent worst unit multiplier
        # per h. The multiplier on the D classes is fixed while h varies.
        for ratio in classes:
            pairs = [
                (b, c, w * u)
                for b, d, w in records_g
                for c, e, u in records_g
                if (d * ratio - e) % g == 0
            ]
            A = sum(mass[v] * mass[(ratio * v) % g] for v in classes)
            assert A == sum(w for b, c, w in pairs)
            for J in [1, 3, 8, 25]:
                total = sum(
                    max(
                        sum(w for b, c, w in pairs if (a * b - c) % h == 0)
                        for a in units(h)
                    )
                    for h in range(J + 1, 2 * J + 1)
                )
                U = max(
                    sum(n % h == 0 for h in range(J + 1, 2 * J + 1))
                    for n in range(1, max(counts))
                )
                # (7) multiplied by J and by the square of the normalizer.
                x, y = U * A, 2 * J * sum(mass.values()) * (L // g)
                assert max(0, total - x - y) ** 2 <= 4 * x * y
                checks += 1
    print("worst-multiplier overlap tests", checks)


def check_crossed_pairs():
    def primes(n):
        return {p for p in range(3, n + 1) if n % p == 0 and len(units(p)) == p - 1}

    # Several unit offsets per odd auxiliary, including different offsets at
    # the same count. Test the two congruences only after enforcing colors.
    records = [
        (b, q, d, e)
        for b in (4, 6, 8, 9, 10, 12)
        for q in (5, 7, 9, 15)
        if gcd(b, q) == 1
        for d in units(b)
        for e in units(q)
    ]
    valid = crossed = shared = old_failure = 0
    for b, q, d, e in records:
        for c, r, f, k in records:
            g, h = gcd(b, c), gcd(q, r)
            j = gcd(b * q, c * r)
            hits = (q * d + b * e - r * f - c * k) % j == 0
            reduced = (q * d - r * f) % g == (b * e - c * k) % h == 0
            if primes(b * c) & primes(q * r):
                crossed += hits != reduced
                continue
            assert j == g * h and hits == reduced
            valid += 1
            if hits and h > 1:
                shared += 1
                old_failure += (b - c) % h != 0
    assert crossed and old_failure
    print(
        "color-compatible CRT pairs",
        valid,
        "hits with shared auxiliary divisor",
        shared,
    )
    print("crossed-pair failures without colors", crossed)
    print("shared hits violating the standard-offset divisor test", old_failure)


def check_exponents():
    tested = 0
    for i in range(1, 100):
        a = F(i, 100)
        for j in range(1, 50):
            d = a * j / 50
            k = (1 - a) / (2 + d / 2)
            w = 2 + a + (2 + d) * k
            assert w == 3 + d * k / 2 == 2 + a - d * k / 2 + (2 + d) * 3 * k / 2 - k
            assert (1 - a) / 2 - d * k / 4 == k
            assert (1 - a) / 2 + d * k / 4 <= 3 * k / 2
            assert (a + d * k) / w > (a + d * (1 - a) / 2) / (3 + d * (1 - a) / 2)
            assert (d * w - a - d * k) * (4 + d) == (4 - a) * d * d + (
                10 + a
            ) * d - 4 * a
            tested += 1
    a, c = F(1, 10**13), F(999, 10**17)
    d = 4 * c
    assert (1 - a) * d * d + (5 + a) * d < 2 * a
    assert (4 - a) * d * d + (10 + a) * d < 4 * a
    print("rational parameter checks", tested)
    print("both strict row tests pass at beta =", a, "and c =", c)


if __name__ == "__main__":
    check_overlap()
    check_crossed_pairs()
    check_exponents()
