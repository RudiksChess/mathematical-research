"""Finite diagnostics of suffix masks, moment identities and the two matrices."""

from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions")
MOD = 1_000_000_007
totals = Counter()


def nonsingular(rows):
    # Inverting all pivots modulo MOD certifies a nonzero rational determinant.
    a = [[v % MOD for v in row] for row in rows]
    for j in range(len(a)):
        i = next(i for i in range(j, len(a)) if a[i][j])
        a[i], a[j] = a[j], a[i]
        inv = pow(a[j][j], -1, MOD)
        for r in range(j + 1, len(a)):
            m = a[r][j] * inv % MOD
            for c in range(j, len(a)):
                a[r][c] = (a[r][c] - a[j][c] * m) % MOD


@lru_cache(None)
def column(j, i, S):
    return sum(
        (-1) ** (i - v) * comb(i, v) * (S + 2 * i - v) ** j for v in range(i + 1)
    )


def derivative(j, i, S):
    return j * column(j - 1, i, S) if j else 0


def matrices(q, shifts, active):
    n = len(shifts)
    k, r = q + n, len(active)
    sums = list(accumulate(shifts))
    alt = list(accumulate(v + 1 + (i % 3) for i, v in enumerate(shifts)))
    nonsingular(
        [[column(j, i, sums[i]) for i in active] for j in range(k - r + 1, k + 1)]
    )
    totals["single determinants"] += 1
    if not all(2 * sum(i >= n - j for i in active) <= q + j for j in range(1, n + 1)):
        return
    for other in (sums, alt):
        rows = []
        for j in range(k - 2 * r + 1, k + 1):
            row = []
            for i in active:
                S, T = sums[i], other[i]
                x = column(j, i, S)
                y = derivative(j, i, S) if S == T else (x - column(j, i, T)) // (S - T)
                row.extend((x, y))
            rows.append(row)
        nonsingular(rows)
        totals["paired determinants"] += 1


def zpower(s, k):
    a = [1]
    for j in range(1, k + 1):
        a.append(a[-1] * (s + 1 - j) // j)
    return a


def step(x, s):
    k = len(x) - 1
    y = zpower(s, k)
    a = [sum(x[j] * y[i - j] for j in range(i + 1)) for i in range(1, k + 1)]
    return [
        (a[i] + (2 * a[i - 1] if i else 0) + (a[i - 2] if i > 1 else 0))
        for i in range(k)
    ]


def signed_example(q, shifts, active):
    # Construct a signed input in z-1 coordinates from the right side of (5).
    n = len(shifts)
    k = q + n
    sums = list(accumulate(shifts))
    B = [(-1) ** i * (i + 1) if i in active else 0 for i in range(n)]
    x = [0] * (k + 1)
    for i in active:
        for j, a in enumerate(zpower(-sums[i] - 2 * i, k - i)):
            x[i + j] += B[i] * a
    for i, s in enumerate(shifts):
        assert x[0] == B[i]
        x = step(x, s)
    assert x == [0] * (q + 1)
    totals["signed examples"] += 1


def dichotomy(q, n):
    for mask in range(1, 1 << n):
        # Bit zero is the LAST shift.
        prefix = [0]
        for j in range(n):
            prefix.append(prefix[-1] + ((mask >> j) & 1))
        length = next((j for j in range(q, n + 1) if 4 * prefix[j] >= j), None)
        if length is None:
            r = mask.bit_length()
            assert 2 * (q + r + 1 - prefix[n]) >= q + r
            totals["sparse masks"] += 1
        else:
            assert all(2 * prefix[j] <= q + j for j in range(1, length + 1))
            assert 8 * prefix[length] >= q + length
            totals["dense masks"] += 1


if __name__ == "__main__":
    for q in (3, 5, 8, 11):
        dichotomy(q, 15)
    shifts = (17, 41, 113, 317, 829, 2221, 10007, 55837)
    for j in range(len(shifts)):
        t = shifts[j:]
        for mask in range(1, 1 << len(t)):
            active = [i for i in range(len(t)) if mask & (1 << i)]
            matrices(5, t, active)
            signed_example(5, t, active)
    for key, value in sorted(totals.items()):
        print(key, value)
