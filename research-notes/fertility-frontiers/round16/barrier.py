"""Finite algebra checks for barrier.md using only standard Python."""

from math import comb, log
from random import Random


def lift(coefficients, shift):
    """Return the known u coefficients after a lift, dropping the last order."""
    return [
        sum(
            a * comb(shift + i + 1 - j, i + 1 - j)
            for j, a in enumerate(coefficients[: i + 2])
        )
        - coefficients[0]
        for i in range(len(coefficients) - 1)
    ]


def difference_degree(values):
    order = 0
    while len(set(values)) > 1:
        order += 1
        values = [b - a for a, b in zip(values, values[1:])]
    assert len(values) >= 2
    return order if values[0] else -1


def test():
    schedules = 0
    for q in range(2, 129):
        scale_sum = 0.0
        ratio = 1 + 16 / q
        for d in range(1, 257):
            scale_sum += ratio ** ((d - 1) // q)
            assert 1 + scale_sum / (q + d) >= (2 + log(q + d)) / (2 + log(q))
            schedules += 1
    print("schedule bounds", schedules)
    rng = Random(12345)
    degree_checks = triple_checks = zero_checks = 0
    for k in range(3, 12):
        for m in range(k + 1):
            offsets = [rng.randrange(3, 30) for _ in range(k - 2)] + [3, 3]
            for trial in range(6):
                v = [0] * m + [1] + [rng.randint(-42, 42) for _ in range(k - m)]
                table = [[] for _ in range(k + 1)]
                for t in range(1, k + 3):
                    a = v
                    counts = [a[0]]
                    for c in offsets:
                        if len(a) == 3:
                            triple = a
                        a = lift(a, t + c)
                        counts.append(a[0])
                    assert any(triple) == any(counts[-3:])
                    triple_checks += 1
                    for s, h in zip(table, counts):
                        s.append(h)
                for i, s in enumerate(table):
                    assert difference_degree(s) == max(i - m, -1)
                    degree_checks += 1
            # Create a signed input whose three tests all vanish at t=1.
            # Choose its coefficients recursively by the triangular identity.
            v = [rng.randrange(-10, 11) for _ in range(k - 2)] + [0, 0, 0]
            for i in range(k - 2, k + 1):
                a = v
                for c in offsets[:i]:
                    a = lift(a, 1 + c)
                v[i] -= a[0]
            for c in offsets[:-2]:
                v = lift(v, 1 + c)
            assert v == [0, 0, 0]
            zero_checks += 1
    print("polynomial degree checks", degree_checks)
    print("three-count tests", triple_checks)
    print("forced signed roots", zero_checks)


if __name__ == "__main__":
    test()
