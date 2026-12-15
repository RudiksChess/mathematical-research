"""Exact polynomial differences and the three-count test in barrier.md."""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd


def step(a, s):
    """u-series through one fewer term, z = 1/(1-u)."""
    out = []
    for i in range(1, len(a)):
        # z times (z^s P - P(1))/u
        padded = a[i] + sum(a[v] * comb(s + i - v - 1, i - v) for v in range(i))
        out.append(padded + (out[-1] if out else 0))
    return out


def trajectory(a, offsets, t):
    counts = [a[0]]
    for c in offsets:
        a = step(a, c + t)
        counts.append(a[0])
    return counts


def degree(xs):
    d = -1
    while any(xs):
        xs = [v - u for u, v in zip(xs, xs[1:])]
        d += 1
    return d


def check(diff, c, J):
    k = len(diff) - 1
    m = next(j for j, a in enumerate(diff) if a)
    rows = [trajectory(diff, c + [J, J], t) for t in range(1, k + 3)]
    for i, values in enumerate(zip(*rows)):
        assert degree(values) == max(-1, i - m)
    for t, row in enumerate(rows, 1):
        a = diff
        for r in c:
            a = step(a, r + t)
        assert (a == [0, 0, 0]) == (row[-3:] == [0, 0, 0])
    assert sum(row[-3:] == [0, 0, 0] for row in rows) <= k
    return sum(row[-3:] == [0, 0, 0] for row in rows)


def build_example(c, t):
    # Reconstruct a nonzero signed input that vanishes after these shifts.
    # Use P = z^(-s) (1+u(1-u) Q), increasing precision by one each time.
    a = [0, 0, 0]
    for r in c[::-1]:
        v = [1] + [x - y for x, y in zip(a, [0] + a)]
        a = [
            sum(v[j] * (-1) ** (i - j) * comb(r + t, i - j) for j in range(i + 1))
            for i in range(len(v))
        ]
    return a


def seed(b, k):
    lo = (b - 1) // 2
    return step([comb(lo + j - 1, j) + comb(lo + j, j) for j in range(k + 2)], 0)


def join(a, b):
    return [sum(a[i] * b[v - i] for i in range(v + 1)) for v in range(len(a))]


def main():
    checks = Counter()
    for k in range(3, 9):
        J = k + 2
        for c in product((J, 2 * J), repeat=k - 2):
            c = list(c)
            for m in range(k + 1):
                a = [0] * m + [1] + [(-1) ** i * (i + 1) for i in range(k - m)]
                check(a, c, J)
                checks["formal inputs"] += 1
            a = build_example(c, 3)
            assert check(a, c, J) >= 1
            checks["planted common roots"] += 1
        family = [
            join(seed(x, k), seed(y, k))
            for x, y in combinations((7, 11, 13, 17, 19, 23), 2)
        ]
        assert len({p[0] for p in family}) == len(family)
        assert all(gcd(*p[:2]) == 1 for p in family)
        for a, b in combinations(family, 2):
            diff = [x - y for x, y in zip(a, b)]
            checks["product common roots"] += check(
                diff, [J + i for i in range(k - 2)], J
            )
            checks["product pairs"] += 1
    for key in sorted(checks):
        print(key, checks[key])


if __name__ == "__main__":
    main()
