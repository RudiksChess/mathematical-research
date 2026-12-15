"""Directed rational certificates for the three finite-alphabet choices."""

import sys
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round14"))
from pressure import estimate


def enclosure(x, sigma):
    """Round x**(-sigma) using integer powers only."""
    a, b = sigma.numerator, sigma.denominator
    S = 10**12
    lhs = x.numerator**a
    rhs = x.denominator**a * S**b
    m = int(float(x) ** -float(sigma) * S)
    while m**b * lhs > rhs:
        m -= 1
    while (m + 1) ** b * lhs <= rhs:
        m += 1
    assert m**b * lhs <= rhs < (m + 1) ** b * lhs
    return Q(m, S), Q(m + 1, S)


def e(j, p):
    v = 1
    while j % (v * p) == 0:
        v *= p
    return v - 1


def sides(u, sigma, doubled, t2, t3):
    z = 1 / (1 - u)
    Z = Q(0)
    for d in range(1 + int(doubled)):
        svals = [s for s in range(97) if s >= d and (d or s != 1)]
        terms = [
            enclosure(z ** (s + 1) * (1 + u * u * z) ** d / u, sigma) for s in svals
        ]
        assert sum(s * lo for s, (lo, hi) in zip(svals, terms)) > 3 * sum(
            hi for lo, hi in terms
        )
        Z += sum(lo for lo, hi in terms)
    ps = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    low = dict.fromkeys(ps, Q(0))
    high = low.copy()
    for j in range(2, 25):
        if j == 6:
            continue
        lo, hi = enclosure(sum(z**k for k in range(2, j + 2)), sigma)
        tilt = t2 ** e(j, 2) * t3 ** e(j, 3)
        a = [(lo * tilt) ** m for m in range(5)]
        b = [(hi * tilt) ** m for m in range(5)]
        Z *= sum(a)
        for p in ps:
            low[p] += e(j, p) * sum(m * v for m, v in enumerate(a)) / sum(b)
            high[p] += e(j, p) * sum(m * v for m, v in enumerate(b)) / sum(a)
    m2 = int(100 * low[2])
    m3 = int(100 * low[3])
    assert Z**100 > t2**m2 * t3**m3
    assert max(high.values()) < 1
    print(
        f"sigma={sigma}, mode upper bound={int(doubled)}, 100 E2 >= {m2}, 100 E3 >= {m3}"
    )
    print("Strict upper bounds for 1000 E_p:", [int(1000 * high[p]) + 1 for p in ps])


def restricted():
    pending = [(Q(1, 8), Q(1))]
    total = 0
    while pending:
        l, r = pending.pop()
        if estimate(l, r, 147, 128, True) < 1:
            total += 1
        else:
            assert r - l > Q(1, 2**18)
            m = (l + r) / 2
            pending.extend([(l, m), (m, r)])
    print("Certified Z(147/128,u)<1 for 1/8<=u<1 on", total, "intervals")
    assert Q(7, 8) ** 6 > Q(4, 5) ** 5
    for d in [0, 1]:
        assert (
            sum((s - 3) * Q(4, 5) ** s for s in range(21) if s >= d and (d or s != 1))
            > 0
        )
    print("Both conditional shift means exceed 3 through cutoff 20 at ratio 4/5.")


if __name__ == "__main__":
    restricted()
    sides(Q(9, 200), Q(176, 125), True, Q(9, 10), Q(1))
    sides(Q(1, 25), Q(32, 25), False, Q(41, 50), Q(24, 25))
