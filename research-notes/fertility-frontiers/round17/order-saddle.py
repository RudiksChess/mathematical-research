"""Exact small examples for order-saddle.md. Python 3.9+, standard library only."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod


def determinant(m):
    n = len(m)
    return sum(
        (-1) ** sum(i > j for i, j in combinations(perm, 2))
        * prod(m[i][j] for i, j in enumerate(perm))
        for perm in permutations(range(n))
    )


def vdm(indices):
    return prod(b - a for a, b in combinations(indices, 2))


def layer(s, i, j):
    return comb(i + 1 - j + s, s) if j <= i + 1 else 0


def rows(k, shifts):
    # Pull the first k+1 coefficient tests backwards.
    mat = [[int(i == j) for j in range(k + 1)] for i in range(k + 1)]
    for s in reversed(shifts):
        mat = [
            [
                sum(v * layer(s, i, j) for i, v in enumerate(row))
                for j in range(len(row) + 1)
            ]
            for row in mat
        ]
    return mat


def minor(mat, columns):
    return determinant([[row[j] for j in columns] for row in mat])


def check_large():
    comparisons = 0
    for k in range(4):
        for shifts in ((1000,), (1000, 1300, 1100), (1000, 2500, 1001, 1200, 10**60)):
            mat = rows(k, shifts)
            a = len(shifts)
            principal = minor(mat, range(k + 1))
            assert principal > 0
            rate = Q((k + 1) * (a + 1), min(shifts))
            for cols in combinations(range(k + 1 + a), k + 1):
                b = sum(j - i for i, j in enumerate(cols))
                assert 0 <= minor(mat, cols) <= 2 * rate**b * principal
                comparisons += 1
    print("Restoration minor ratios checked", comparisons)


def check_walk():
    # Independent tuple propagation by minors, versus derivatives of rows.
    x = Q(1, 7)
    comparisons = 0
    for k in range(3):
        for shifts in product((0, 2), repeat=4):
            initial = tuple(range(k + 1))
            prob = {initial: Q(1)}
            for t, s in enumerate(reversed(shifts)):
                dst = defaultdict(Q)
                for src, weight in prob.items():
                    for target in combinations(range(k + t + 2), k + 1):
                        num = determinant(
                            [[layer(s, i, j) for j in target] for i in src]
                        )
                        assert num >= 0
                        if num:
                            exponent = sum(src) + k + 1 - sum(target)
                            dst[target] += (
                                weight
                                * num
                                * Q(vdm(target), vdm(src))
                                * x**exponent
                                * (1 - x) ** ((s + 1) * (k + 1))
                            )
                assert 0 < sum(dst.values()) <= sum(prob.values())
                prob = dst
                mat = rows(k, shifts[-t - 1 :])
                weight = prod((1 - x) ** (-d - 1) / x for d in shifts[-t - 1 :])
                jet = [
                    [
                        sum(v * (-j) ** power * x ** (-j) for j, v in enumerate(row))
                        for power in range(k + 1)
                    ]
                    for row in mat
                ]
                left = abs(determinant(jet)) / weight ** (k + 1)
                right = x ** (-sum(initial)) * vdm(initial) * sum(prob.values())
                assert left == right
                comparisons += 1
    print("Exact Wronskian identities checked", comparisons)


def convolution(a, b, length):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(length)]


def letter(s, doubled, sides, length):
    def power(p, i):
        return comb(p + i - 1, i)

    out = [power(s + 1, i) for i in range(length)]
    if doubled:
        out = convolution(out, [1, 0] + [1] * (length - 2), length)
    for side in sides:
        out = convolution(
            out,
            [sum(power(h, i) for h in range(2, side + 2)) for i in range(length)],
            length,
        )
    return out


def check_forward():
    # Compare direct signed lifts to all unrestricted terms less their
    # boundary corrections, and then to the reversed coefficient tests.
    n = 18
    signed = [(-1) ** i * (i * i - 2) for i in range(n)]
    alphabet = [
        letter(0, False, [], n),
        letter(2, True, [2, 3], n),
        letter(9, False, [4], n),
    ]
    comparisons = 0
    for reg in product(alphabet, repeat=4):
        g = signed
        terms = []
        for a in reg:
            terms.append(g[0] * a[0])
            g = convolution(g, a, len(g))[1:]
        bulk = signed
        for a in reg:
            bulk = convolution(bulk, a, n)
        for i, term in enumerate(terms):
            tail = [term] + [0] * (n - 1)
            for a in reg[i + 1 :]:
                tail = convolution(tail, a, n)
            for j in range(n - i):
                bulk[i + j] -= tail[j]
        assert bulk == [0] * len(reg) + g
        end = (0, 2, 0, 2, 1300, 10**35)
        terminal = g
        for s in end:
            terminal = convolution(terminal, letter(s, False, [], n), len(terminal))[1:]
        for v, row in enumerate(rows(4, end)):
            assert terminal[v] == sum(x * y for x, y in zip(row, g))
            comparisons += 1
    print("Signed terminal coefficients checked", comparisons)


if __name__ == "__main__":
    check_large()
    check_walk()
    check_forward()
