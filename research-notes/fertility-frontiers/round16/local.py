"""Exact signed Laurent tests for local.md and robust.md. Python 3.9+."""

from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, product
from math import comb, prod

if not __debug__:
    raise SystemExit("Enable assertions for the finite tests.")


def add(a, b, factor=1):
    c = dict(a)
    for e, x in b.items():
        c[e] = c.get(e, 0) + factor * x
    return {e: x for e, x in c.items() if x}


def shift(a, s):
    return {e + s: x for e, x in a.items()}


def lift_factor(a, t):
    # Multiply by ((z-1)/z^2)^t in one operation.
    c = {}
    for i in range(t + 1):
        c = add(c, shift(a, i - 2 * t), comb(t, i) * (-1) ** (t - i))
    return c


def moment(a, j):
    return sum(x * (-e) ** j for e, x in a.items())


def backwards(shifts, counts, terminal):
    states = [terminal]
    for s, B in reversed(list(zip(shifts, counts))):
        v = add(lift_factor(states[-1], 1), {0: B})
        assert moment(v, 0) == B
        states.append(shift(v, -s))
    return states[::-1]


def norm(a, top, W):
    return max(Q(abs(moment(a, m)), W**m) for m in range(top + 1))


def col(s, i, m):
    return sum(
        (-1) ** (i - v) * comb(i, v) * (s + 2 * i - v) ** m for v in range(i + 1)
    )


def determinant(a):
    n = len(a)
    x = [list(map(Q, row)) for row in a]
    value = Q(1)
    for i in range(n):
        j = next(j for j in range(i, n) if x[j][i])
        x[j], x[i] = x[i], x[j]
        value *= x[i][i] * (-1 if i != j else 1)
        for j in range(i + 1, n):
            ratio = x[j][i] / x[i][i]
            for k in range(i, n):
                x[j][k] -= ratio * x[i][k]
    return value


def paired(shifts, alt):
    xs, ys = map(list, map(accumulate, (shifts, alt)))
    rows = []
    for m in range(2 * len(xs)):
        values = []
        for i, (x, y) in enumerate(zip(xs, ys)):
            c = col(x, i, m)
            if x != y:
                dd = Q(c - col(y, i, m), x - y)
            else:
                dd = m * col(x, i, m - 1) if m else 0
            values.extend((c, dd))
        rows.append(values)
    assert determinant(rows)
    stats["paired matrices"] += 1


def verify(q, b, scales, shifts, weights, terminal):
    d = len(shifts)
    F = backwards(shifts, weights, terminal)
    Z = norm(terminal, q, scales[-1])
    stats["approximate paths" if Z else "exact paths"] += 1
    for t in range(b, d + 1, b):
        W, r = scales[t - 1], d - t
        local = shifts[t - b : t]
        partial = list(accumulate(local))
        G = F[t]
        tail = shift(lift_factor(terminal, r), -sum(shifts[t:]))
        A = norm(G, q + r, W)
        error = Z * Q(scales[-1], W) ** (q + r) / scales[-1] ** r
        corrected = A + W**16 * error
        for v in range(q + r + 1):
            # Exact terminal error in the reversed tail.
            value = moment(tail, v)
            if v < r:
                assert value == 0
            else:
                coeff = 0
                for i in range(v - r + 1):
                    coeff += (
                        comb(v, i)
                        * col(sum(shifts[t:]), r, v - i)
                        * moment(terminal, i)
                    )
                assert value == coeff
            assert moment(G, v) == value + sum(
                weights[t + i] * col(S, i, v)
                for i, S in enumerate(accumulate(shifts[t:]))
            )
            stats["tail moments"] += 1
        assert W**12 * norm(G, b - 1, W) <= corrected
        for v in range(2 * b):
            rem = shift(lift_factor(G, b), -partial[-1])
            c = sum(weights[t - b + i] * col(S, i, v) for i, S in enumerate(partial))
            assert moment(F[t - b], v) == moment(rem, v) + c
            if v < b:
                assert moment(rem, v) == 0
            stats["local moments"] += 1
        for i in range(t - b, t):
            if weights[i] and abs(weights[i]) * W ** (t + 8 - i) >= corrected:
                stats["marks"] += 1
            elif weights[i]:
                stats["weak nonzero"] += 1
            if not Z and t == d and weights[i]:
                assert abs(weights[i]) * W ** (t + 8 - i) >= corrected


stats = Counter()
if __name__ == "__main__":
    q, b = 10, 2
    scales = [2**s for s in (32, 32, 96, 96, 288, 288)]
    shifts = [w * (11 + 2 * (i % b)) // 8 for i, w in enumerate(scales)]
    for i in range(0, 6, 2):
        pair = shifts[i : i + 2]
        for x, y in product(range(-1, 2), repeat=2):
            paired(pair, [pair[0] + x, pair[1] + y])
    for bits in product((0, 1), repeat=6):
        weights = [
            v * (-1) ** i * prod(scales[:i]) * scales[-1] ** 20
            for i, v in enumerate(bits)
        ]
        for terminal in ({}, {0: 2, 1: -1}):
            verify(q, b, scales, shifts, weights, terminal)
        # Perturb an unmarked shift and compensate at the next slot.
        original = backwards(shifts, weights, {})[0]
        for i in range(5):
            if not weights[i]:
                alt = shifts[:]
                alt[i] += 1
                alt[i + 1] -= 1
                assert backwards(alt, weights, {})[0] == original
                assert all(
                    sum(shifts[: j + 1]) == sum(alt[: j + 1])
                    for j in range(6)
                    if weights[j]
                )
                stats["compensated changes"] += 1
    for item in sorted(stats.items()):
        print(*item)
