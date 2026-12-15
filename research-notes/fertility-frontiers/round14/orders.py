"""Orderings with fixed content. All arithmetic here uses integers."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod


@lru_cache(None)
def letter(s, d, n):
    # A=z^(s+1) + d*u^2*z^(s+2)
    return tuple(
        comb(s + j, j) + (d * comb(s + j - 1, j - 2) if j >= 2 else 0)
        for j in range(n + 1)
    )


def lift(f, i):
    a = letter(*i, len(f) - 1)
    return tuple(sum(a[j] * f[t - j] for j in range(t + 1)) for t in range(1, len(f)))


def run(alphabet, content, tail):
    n = sum(content)
    counts = [Counter() for _ in range(3)]
    checks = 0

    def visit(f, left):
        nonlocal checks
        if not any(left):
            for i in tail:
                f = lift(f, i)
            for k, c in enumerate(counts):
                c[f[: k + 1]] += 1
            return
        if sum(left) == 2:
            for i, j in combinations([v for v, m in zip(alphabet, left) if m], 2):
                ij = lift(lift(f, i), j)
                ji = lift(lift(f, j), i)
                a = letter(*i, len(f) - 1)
                b = letter(*j, len(f) - 1)
                assert all(
                    x - y == f[0] * (A - B) < 0
                    for x, y, A, B in zip(ij, ji, a[2:], b[2:])
                )
                checks += 1
        for j, i in enumerate(alphabet):
            if left[j]:
                left[j] -= 1
                visit(lift(f, i), left)
                left[j] += 1

    # F_0=z+z^2
    visit(tuple(j + 2 for j in range(n + len(tail) + 3)), list(content))
    size = factorial(n) // prod(factorial(j) for j in content)
    assert all(sum(c.values()) == size for c in counts)
    pairs = [sum(m * (m - 1) // 2 for m in c.values()) for c in counts]
    print(
        "Content",
        content,
        "tail",
        tail,
        "histories",
        size,
        "swap checks",
        checks,
        "pairs",
        pairs,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    A = ((0, 0), (1, 1), (2, 0), (2, 1))
    for tail in [(), ((2, 0),)]:
        run(A, (3, 3, 3, 2), tail)
