"""Independent toy-size checks of dense.md. Only standard Python 3.9+.

The signed examples exercise (5) exactly. They are not legal word pairs.
Small integer scales exercise matrix arithmetic, not asymptotic thresholds.
"""

from collections import Counter
from itertools import accumulate, product
from math import comb


def suffix_ok(indices, length, q):
    return all(
        2 * sum(i >= length - r for i in indices) <= q + r for r in range(1, length + 1)
    )


def patterns():
    totals = Counter()
    for d in range(1, 15):
        for q in (2, 4, 7, 15):
            for mask in range(1, 1 << d):
                # Bit zero is the final index.
                length = next(
                    (
                        r
                        for r in range(q, d + 1)
                        if 4 * bin(mask % (1 << r)).count("1") >= r
                    ),
                    None,
                )
                if length is None:
                    totals["sparse"] += 1
                    i = d - mask.bit_length()
                    a = bin(mask).count("1")
                    m = q + d - a + 1
                    assert 2 * (m - i) >= q + d - i
                    # In units of L, the exponent saving is at least 500.
                    assert 1000 * (m - i) >= 500 * (q + d - i)
                else:
                    totals["dense"] += 1
                    indices = [
                        i for i in range(length) if (mask >> (length - i - 1)) & 1
                    ]
                    assert suffix_ok(indices, length, q)
                    assert 1000 * len(indices) >= 125 * (q + length)
    print("Nonempty masks, sparse and dense:", totals["sparse"], totals["dense"])


def basis(i, t):
    """Multiply z^(-t) by ((z-1)/z^2)^i in the Laurent basis."""
    f = {-t: 1}
    for _ in range(i):
        g = Counter()
        for e, c in f.items():
            g[e - 1] += c
            g[e - 2] -= c
        f = g
    return f


def moment(f, j):
    return sum(c * (-e) ** j for e, c in f.items())


def signed_systems():
    q = 3
    shifts = (3, 7, 5, 12, 14, 21)
    n = len(shifts)
    checks = 0
    for B in product((0, 3, -4), repeat=n):
        # Synthesize signed Laurent states backwards from a terminal zero
        # of order q+1. Use z^(-s)(B_i + (z-1)z^(-2) F_{i+1}).
        state = {i: (-1) ** (q + 1 - i) * comb(q + 1, i) for i in range(q + 2)}
        for start in reversed(range(n)):
            s = shifts[start]
            f = Counter({-s: B[start]})
            for e, c in state.items():
                f[e - s - 1] += c
                f[e - s - 2] -= c
            state = f
            assert sum(f.values()) == B[start]
            length = n - start
            sums = list(accumulate(shifts[start:]))
            rhs = Counter()
            for i, t in enumerate(sums):
                for e, c in basis(i, t).items():
                    rhs[e] += B[start + i] * c
            for j in range(q + length + 1):
                assert moment(f, j) == moment(rhs, j)
                checks += 1
            # The very next moment detects the terminal error.
            assert moment(f, q + length + 1) != moment(rhs, q + length + 1)
    print("Signed Laurent identities on all suffixes:", checks)


def full_rank(columns):
    """Exact certificate of nonsingularity by reduction modulo 10^9+7."""
    p = 1_000_000_007
    a = [list(row) for row in zip(*columns)]
    for j in range(len(a)):
        h = next((i for i in range(j, len(a)) if a[i][j] % p), None)
        if h is None:
            return False
        a[j], a[h] = a[h], a[j]
        v = pow(a[j][j], -1, p)
        for i in range(j + 1, len(a)):
            c = a[i][j] * v % p
            for r in range(j, len(a)):
                a[i][r] = (a[i][r] - c * a[j][r]) % p
    return True


def matrices():
    # The suffix list includes cuts inside the 3-letter groups. The paired
    # matrices use both actual divided differences and coincident points.
    ordinary = paired = rejected = 0
    shifts = (13, 16, 14, 151, 163, 136, 1482, 1675, 1394)
    for q in (3, 6):
        for length in range(1, 1 + len(shifts)):
            s = shifts[-length:]
            t = list(accumulate(s))
            v = list(accumulate(x + (i % 3 == 1) for i, x in enumerate(s)))
            last = q + length
            cols, sec, der = [], [], []
            for i in range(length):
                f = basis(i, t[i])
                hit = basis(i, v[i])
                base = [moment(f, j) for j in range(last + 1)]
                slope = [0] + [j * base[j - 1] for j in range(1, last + 1)]
                diff = slope[:]
                if t[i] != v[i]:
                    for j in range(last + 1):
                        diff[j], rem = divmod(moment(hit, j) - base[j], v[i] - t[i])
                        assert not rem
                        assert (
                            3 * base[j] - 5 * moment(hit, j)
                            == -2 * base[j] + 5 * (t[i] - v[i]) * diff[j]
                        )
                cols.append(base)
                sec.append(diff)
                der.append(slope)
            for mask in range(1, 1 << length):
                I = [i for i in range(length) if (mask >> i) & 1]
                a = len(I)
                assert full_rank([cols[i][-a:] for i in I])
                ordinary += 1
                if not suffix_ok(I, length, q):
                    rejected += 1
                    continue
                for slopes in (sec, der):
                    assert full_rank(
                        [c[-2 * a :] for i in I for c in (cols[i], slopes[i])]
                    )
                    paired += 1
                # Recover all active shifts from the fixed partial sums,
                # retaining an independent choice of each inactive shift.
                alternative = []
                running = 0
                for i in range(length):
                    x = t[i] - running if i in I else s[i] + 1
                    alternative.append(x)
                    running += x
                assert all(sum(alternative[: i + 1]) == t[i] for i in I)
    print("Nonsingular single and paired systems:", ordinary, paired)
    print("Subsets skipped by the paired row condition:", rejected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    patterns()
    signed_systems()
    matrices()
