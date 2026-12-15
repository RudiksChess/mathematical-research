"""Integer checks of both three-test determinants and active-position decoding."""

from itertools import accumulate, combinations, product
from math import comb


def det(rows):
    a = [list(row) for row in rows]
    prev = 1
    for i in range(len(a) - 1):
        assert a[i][i]
        for j in range(i + 1, len(a)):
            for l in range(i + 1, len(a)):
                num = a[i][i] * a[j][l] - a[j][i] * a[i][l]
                assert num % prev == 0
                a[j][l] = num // prev
        prev = a[i][i]
    return a[-1][-1]


def lift(f, s):
    # Multiply by z^s in u, delete the first coefficient, then multiply by z.
    return list(
        accumulate(
            sum(c * comb(s + j - i - 1, j - i) for i, c in enumerate(f[: j + 1]))
            for j in range(1, len(f))
        )
    )


def column(i, x, k):
    return tuple(comb(x, j - i) if j >= i else 0 for j in range(k + 1))


def checks():
    triple = paired = decodes = 0
    for d in range(1, 7):
        k = d + 2
        for shifts in product((4, 7), repeat=d):
            rows = []
            for l in range(k + 1):
                f = [int(i == l) for i in range(k + 1)]
                for s in shifts:
                    f = lift(f, s)
                rows.append(f)
            for j in range(d + 1):
                assert det(rows[j : j + 3]) >= comb(4, 3) ** (d - j)
                triple += 1
            sums = list(accumulate(shifts))
            for h in range(1, min(d, 3) + 1):
                for active in combinations(range(d), h):
                    for gaps in product((0, 1, 3), repeat=h):
                        gap = dict(zip(active, gaps))
                        cols = []
                        for i, S in enumerate(sums):
                            cols.append(column(i, S + i, d + h - 1))
                            if i in active:
                                cols.append(column(i + 1, S + i + gap[i], d + h - 1))
                        assert det(cols) > 0
                        paired += 1
    # Force hits of every support size by reversing all steps in u.
    d = 4
    for h in range(1, 4):
        for active in combinations(range(d), h):
            seen = {}
            for shifts in product((4, 5, 6), repeat=d):
                sums = list(accumulate(shifts))
                for signs in product((-1, 1), repeat=h):
                    B = dict(zip(active, signs))
                    f = [0, 0, 0]
                    for i in reversed(range(d)):
                        # z^{-s}(B_i + u(1-u)F_{i+1})
                        g = [B.get(i, 0)] + [x - y for x, y in zip(f, [0] + f)]
                        f = [
                            sum(
                                g[j] * (-1) ** (r - j) * comb(shifts[i], r - j)
                                for j in range(r + 1)
                            )
                            for r in range(len(g))
                        ]
                    key = (
                        tuple(f),
                        tuple(s for i, s in enumerate(sums) if i not in active),
                        tuple(sums[i] // 2 for i in active),
                    )
                    assert seen.setdefault(key, (shifts, signs)) == (shifts, signs)
                    for i, s in enumerate(shifts):
                        assert f[0] == B.get(i, 0)
                        f = lift(f, s)
                    assert f == [0, 0, 0]
                    decodes += 1
    terminal = 0
    J = 256
    for k in range(3, 13):
        d = k - 2
        for shifts in (
            (J,) * d,
            (3 * J,) * d,
            tuple(J * (1 + i % 3) for i in range(d)),
        ):
            x = [s + i for i, s in enumerate(accumulate(shifts))]
            for h in range(1, d + 1):
                rows = range(k - h + 1, k + 1)
                for active in combinations(range(d), h):
                    D = sum(rows) - sum(active)
                    assert 3 * h <= D <= k * k
                    cols = [column(i, x[i], k)[-h:] for i in active]
                    assert det(cols) >= comb(J, D)
                    terminal += 1
    print("terminal minors:", terminal)
    print("three-row minor bounds:", triple)
    print("paired Pascal minors:", paired)
    print("forced hits decoded:", decodes)


if __name__ == "__main__":
    checks()
