"""Exact certificate for upper.md. Run with Python 3.9 or later."""

from itertools import accumulate
from functools import lru_cache
from fractions import Fraction
from math import isqrt
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions")


def catalogue(B=512):
    W, Z = 4, 16
    width = 2 + 2 * (B.bit_length() - 1)
    unit = (1,) + (0,) * (width - 1)
    records = [[] for _ in range(B // 2 + 1)]
    cells = []
    totals = Counter()
    pads = {(0, 0): unit}

    def pad(n, j):
        if (n, j) not in pads:
            if j:
                pads[n, j] = correct(pad(n, j - 1))
            else:
                pads[n, j] = tuple(accumulate(pad(n - 1, 0)))
        return pads[n, j]

    def correct(a):
        return tuple(x - y + z for x, y, z in zip(a, (0,) + a, (0, 0) + a))

    def shift(a):
        return tuple(accumulate(a[1:]))

    def mul(a, b):
        return tuple(
            sum(a[j] * b[i - j] for j in range(i + 1))
            for i in range(min(len(a), len(b)))
        )

    # Here b denotes the balance cap alpha and h0 is in units of 1/32.
    def save(v, g, b, h0, b0):
        h = v[0]
        if h > B:
            return
        assert 32 * h >= h0 and b0 >= b
        totals[g, h, b, h0, b0] += 1
        if h <= B // 2:
            length = 2 + 2 * ((B // h).bit_length() - 1)
            assert len(v) >= length
            records[h].append((v[:length], g, b))

    # v holds the child product, g and b the bin and balance sums.
    def build(v, g, d, b, first, last):
        h, D = v[:2]
        for j in range(B + 1):
            n0 = max(0, 4 * j - 2 * d)
            if D + (n0 - j) * h > B:
                if 2 * j >= d:
                    break
                continue
            for n in range(n0, (B - D) // h + j + 1):
                if n == 1 or not d + n // 2:
                    continue
                tight = 2 * j == d + n // 2
                m = g + (n - j) * W
                f = shift(mul(v, pad(n, j)))
                w = 1 - j + b
                save(
                    f,
                    min(Z * W, (m + 3 * W) // 2),
                    min(1 - int(tight), w),
                    8 * m * h,
                    w,
                )
                if not tight and (n != 2 or d):
                    save(
                        shift(correct(f)),
                        max(5 * W // 2, min(Z * W, (m + 7 * W) // 4)),
                        min(0, w),
                        m * (m + W) * h,
                        w,
                    )
        for i in range(first, last):
            a, p, r = cells[i]
            if h * a[0] > B // 2:
                break
            t = mul(v, a)
            if t[1] - ((d + 1) // 2) * t[0] <= B:
                build(t, g + p, d + 1, b + r, i, last)

    build(unit, 0, 0, 0, 0, 0)
    for h in range(2, B // 2 + 1):
        for v, g, b in records[h]:
            cells.append((v, g, b))
            build(v, g, 1, b, 0, len(cells))
    return list(totals.items())


S = 10**16
N, D = 72, 36
lam = Fraction(18, 25)
bins = range(10, 65)

# fmt: off
target = [0]*10 + [
    321487, 52411, 229487, 28841, 124358, 32993, 86761, 29625, 75884, 28587,
    61038, 26286, 49871, 23607, 45334, 22578, 39463, 21089, 34537, 19534,
    31899, 18560, 28773, 17468, 26013, 16371, 24258, 15519, 24756, 14622,
    22033, 14316, 22764, 13871, 21214, 13046, 20484, 13198, 19827, 12946,
    18754, 12477, 18203, 12215, 17454, 11864, 16606, 11492, 16026, 11163,
    15343, 10809, 14642, 10455, 929891]

# fmt: on
X = [t * (S // 10**6) for t in target]


def up(a, b=S):
    return (a + b - 1) // b


@lru_cache(None)
def power(m32, tilt=0, exponent=9):
    """Floor of S * lam**tilt * (m32/32)**(-exponent/4)."""
    q = S * lam**tilt
    return isqrt(
        isqrt((q.numerator**4 * 32**exponent) // (q.denominator**4 * m32**exponent))
    )


def correction():
    cat = catalogue()
    print("finite codes", sum(r for _, r in cat))
    base, rebate = [0] * 65, [0] * 65
    for (v, h, b, h32, b0), r in cat:
        weight = power(32 * h, -b) + 1
        base[v] += weight * r
        rebate[v] += (power(h32, -b0) - weight) * r
    print("min initial slack", min(X[v] - base[v] for v in bins))
    assert all(base[v] < X[v] for v in bins)
    return rebate


def multiset():
    # Power sums for one bin, then logarithmic derivative recurrence.
    p = [[0] * 65 for _ in range(D)]
    for v in bins:
        low = 2 if v == 10 else max(3, (v + 1) // 2 - 3)
        c = power(32 * low, -1) + 1
        assert c * 10 < 3 * S
        p[1][v] = X[v]
        for k in range(2, D):
            p[k][v] = up(c * p[k - 1][v])
    M = [[S]]
    for d in range(1, D):
        a = [0] * (64 * d + 1)
        for k in range(1, d + 1):
            prev = M[d - k]
            for v in bins:
                f = p[k][v]
                shift = k * v
                for i in range(10 * (d - k), len(prev)):
                    a[i + shift] += f * prev[i]
        M.append([up(t, d * S) for t in a])
    return M


def bound(M):
    y = [0] * 65
    C = 1 / (lam * (1 - lam))
    for d, a in enumerate(M):
        for t in range(-(d // 2), N):
            q1 = q2 = Fraction(0)
            for j in range(max(0, -t), (2 * d + t) // 3 + 1):
                n = t + j
                if n == 1 or d + n // 2 == 0:
                    continue
                q1 += lam ** (j - 1)
                if 2 * j < d + n // 2 and (n != 2 or d):
                    q2 += lam ** (j - 1)
            if not q1:
                continue
            A = up(S * q1.numerator, q1.denominator)
            B = up(S * q2.numerator, q2.denominator)
            for s in range(10 * d, len(a)):
                r = s + 4 * t
                assert r >= 8
                y[min(64, (r + 12) // 2)] += a[s] * A * (power(8 * r) + 1)
                if B:
                    y[min(64, max(10, (r + 28) // 4))] += (
                        a[s] * B * (power(r * (r + 4)) + 1)
                    )
        # Infinite t tail at the current arity.
        q = C * Fraction(1001, 1000) * Fraction(4, 5)
        A = up(S * q.numerator, q.denominator)
        y[64] += sum(
            w * A * (power(8 * (s + 4 * (N - 1)), 0, 5) + 1) for s, w in enumerate(a)
        )
    y = [up(a, S * S) for a in y]
    assert sum(X) < 3 * S
    md = Fraction(1)
    for d in range(D):
        md *= Fraction(30 + 3 * d, 10 * (d + 1))
    assert 2 * (30 + 3 * D) < 10 * (D + 1)
    tail = 4 * C * md
    y[64] += up(S * tail.numerator, tail.denominator)
    print("arity tail bound", up(S * tail.numerator, tail.denominator))
    return y


if __name__ == "__main__":
    print("scale", S)
    print("sum of targets", sum(X))
    rebate = correction()
    y = bound(multiset())
    slack = [X[v] + rebate[v] - y[v] for v in bins]
    print("minimum final slack", min(slack), "in bin", 10 + slack.index(min(slack)))
    print("last bin slack", slack[-1])
    assert min(slack) > 0
