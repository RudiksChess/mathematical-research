"""Rational tests of the two-sided row normalization, including zero tails."""

from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, product
from math import prod

from local import backwards, col, determinant, lift_factor, moment, norm, shift


def check(scales, shifts, q, indices, stats):
    d = len(scales)
    K = d + q
    m = K - len(indices)
    lam = [scales[0]] * m + [scales[i] for i in indices]
    C = [1]
    for x in lam:
        C.append(C[-1] * x)
    g = {x: max(F(x**v, c) for v, c in enumerate(C)) for x in set(scales)}
    for W, gw in g.items():
        J = sum(x <= W for x in lam)
        assert gw == F(W**J, C[J])
        for v in range(K + 1):
            for T, gt in g.items():
                if (T <= W and v >= J) or (T >= W and v <= J):
                    assert F(T, W) ** v * gw <= gt
                    stats["cut inequalities"] += 1
    if not indices:
        return
    S = list(accumulate(shifts))
    mat = [[col(S[i], i, v) for i in indices] for v in range(m + 1, K + 1)]
    scaled = [
        [F(col(S[i], i, v) * scales[i] ** i, C[v]) / g[scales[i]] for i in indices]
        for v in range(m + 1, K + 1)
    ]
    expected = prod(scales[i] ** (v - i) for v, i in enumerate(indices, m + 1))
    assert determinant(scaled) == determinant(mat) / expected != 0
    stats["minor normalizations"] += 1

    # Reconstruct an actual signed trajectory in which exactly the chosen
    # amplitudes are nonzero. These are identities at toy scales.
    B = [(-1) ** i * (i + 1) if i in indices else 0 for i in range(d)]
    for terminal in ({}, {-2: 1, 1: -1}):
        states = backwards(shifts, B, terminal)
        Z = norm(terminal, q, scales[-1])
        end = shift(lift_factor(terminal, d), -S[-1])
        uz = Z * F(scales[-1] ** (q + 16), scales[0] ** K)
        for t in range(2, d + 1, 2):
            W = scales[t - 1]
            error = Z * F(scales[-1], W) ** (K - t) / scales[-1] ** (d - t)
            assert F(W**16, W**t) * error * g[W] <= uz
            E = shift(lift_factor(states[t], t), -S[t - 1])
            for v in range(K + 1):
                earlier = moment(states[0], v) - sum(
                    B[i] * col(S[i], i, v) for i in range(t)
                )
                later = moment(end, v) + sum(
                    B[i] * col(S[i], i, v) for i in range(t, d)
                )
                assert earlier == later == moment(E, v)
                stats["two-sided moment identities"] += 1
    if max(indices) < d // 2:
        stats["long zero tails"] += 1


def main():
    stats = Counter()
    for D in (2, 3, 4):
        scales = [11 ** (i // 2 + 1) for i in range(2 * D)]
        shifts = [w * (11 + 2 * (i % 2)) // 8 for i, w in enumerate(scales)]
        for bits in product((0, 1), repeat=2 * D):
            check(scales, shifts, 10, [i for i, v in enumerate(bits) if v], stats)
    for key in sorted(stats):
        print(key, stats[key])


if __name__ == "__main__":
    main()
