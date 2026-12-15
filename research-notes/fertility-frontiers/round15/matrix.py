"""Integer tests for simultaneous recovery. No large analytic thresholds assumed."""

from fractions import Fraction as F
from itertools import accumulate, product
from math import comb, factorial, isqrt, prod


def det(matrix):
    # Fraction-free Bareiss elimination, with row pivoting.
    a = [row[:] for row in matrix]
    sign = prev = 1
    n = len(a)
    for i in range(n - 1):
        h = next((j for j in range(i, n) if a[j][i]), None)
        if h is None:
            return 0
        if h != i:
            a[i], a[h] = a[h], a[i]
            sign = -sign
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                a[j][k], r = divmod(a[i][i] * a[j][k] - a[i][k] * a[j][i], prev)
                assert not r
        prev = a[i][i]
    return sign * a[-1][-1]


def deriv(j, i, t):
    return 0 if j < i else factorial(j) // factorial(j - i) * t ** (j - i)


def column(j, i, t):
    return sum(
        (-1) ** (i - v) * comb(i, v) * (t + 2 * i - v) ** j for v in range(i + 1)
    )


def lift(p, s):
    out = [0] * (len(p) + s + 1)
    x = 0
    for j in range(len(out) - 1, 1, -1):
        if j >= s + 1:
            x += p[j - s - 1]
        out[j] = x
    return out


def moment(p, j, h=0):
    return sum(v * (i + h) ** j for i, v in enumerate(p))


def ident(p, shifts):
    # P - z^(-S) a^l Q = sum H_i a^i z^(-S_{i+1}).
    q = p
    counts = []
    for s in shifts:
        counts.append(sum(q))
        q = lift(q, s)
    l = len(shifts)
    for j in range(2 * l + 4):
        a = moment(p, j)
        last = sum(
            (-1) ** (l - v) * comb(l, v) * moment(q, j, v - 2 * l - sum(shifts))
            for v in range(l + 1)
        )
        rhs = sum(
            (-1) ** j * counts[i] * column(j, i, t)
            for i, t in enumerate(accumulate(shifts))
        )
        assert a - last == rhs
    return 2 * l + 4


def cramer(q, b, D):
    # Three distinct scales at most. Use rational increments 3/2.
    k = q + b * D
    pair = 0
    y = [3 * (i + 1) for i in range(b)]  # rescaled by 2, rank unchanged
    for m in range(1, k - 2 * b + 2):
        assert det(
            [
                [deriv(j, i + a, t) for i, t in enumerate(y) for a in [0, 1]]
                for j in range(m, m + 2 * b)
            ]
        )
        pair += 1
    assert det(
        [
            [deriv(j, a, 0) for a in [0, 1]]
            + [deriv(j, i + a, t) for i, t in enumerate(y) for a in [0, 1]]
            for j in range(2 * b + 2)
        ]
    )
    scale = [1000 ** (h + 1) for h in range(D) for _ in range(b)]
    nc = nref = 0
    for start in range(0, len(scale), b):
        T = scale[start:]
        S = list(accumulate([t * 3 // 2 for t in T]))
        l = len(T)
        for r in range(l):
            m = q + 1 + r
            for first in range(start, len(scale), b):
                g = range(max(r, first - start), first - start + b)
                if g:
                    assert det([[deriv(q + 1 + i, j, y[j % b]) for j in g] for i in g])
                    nref += 1
            A = [[column(j, i, S[i]) for i in range(r, l)] for j in range(m, q + l + 1)]
            a = det(A)
            assert a
            # Check the scale-factor comparison for Cramer with a low row.
            sizes = [T[i] for i in range(r, l)]
            den = prod(t ** (q + 1) for t in sizes)
            for h in range(len(A)):
                for j in [0, m - 1]:
                    powers = list(range(m, q + l + 1))
                    powers[h] = j
                    maxprod = prod(
                        F(t) ** (p - i)
                        for i, (t, p) in enumerate(zip(sizes, sorted(powers)), r)
                    )
                    assert maxprod * sizes[0] ** (m + h - j) <= den
                    nc += 1
    return pair + 1, nref, nc


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    n = sum(
        ident(p, s)
        for p in [[0, 0, 1, 1], [0, 0, 5, 4, 2, 1], [1]]
        for d in range(2, 6)
        for s in product([2, 4], repeat=d)
    )
    print("Exact moment expansion identities:", n)
    tests = [cramer(q, q // 5, D) for q, D in [(10, 2), (15, 3), (20, 3)]]
    print(
        "Reference pairs, tail minors and Cramer scale tests:",
        tuple(map(sum, zip(*tests))),
    )
    # Actual finite jets rather than moments. These small shifts illustrate only.
    for d in (2, 3, 4):
        k = 2 * d + 1
        seen = set()
        for p in ([0, 0, 1, 1], [0, 0, 2, 1], [0, 0, 1, 1, 1]):
            for s in product(range(9, 14), repeat=d):
                v = p
                for t in s:
                    v = lift(v, t)
                h = -(moment(v, 1) // sum(v))
                key = tuple(moment(v, j, h) for j in range(k - d + 1))
                assert key not in seen
                seen.add(key)
        print("Small block length", d, "distinct normalized jets", len(seen))
    for k in range(10**12, 10**13, 1000000007):
        q = round(k ** (2 / 3))
        q += q**3 < k * k
        assert (q - 1) ** 3 < k * k <= q**3
        b = q // 5
        D = (k - q + b - 1) // b
        assert k <= q + D * b < k + b and D**5 <= q**3 and 64 * D <= q
        q = 1 + isqrt(1024 * k - 1)
        b = q // 5
        D = (k - q + b - 1) // b
        assert k <= q + D * b < k + b and 64 * D <= q and 2 * q <= k
    print("Both integer grouping checks passed.")


if __name__ == "__main__":
    main()
