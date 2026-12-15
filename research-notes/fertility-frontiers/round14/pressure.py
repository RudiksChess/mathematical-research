"""Certify a bracket for the pressure root. Only integer inequalities decide."""

from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise SystemExit("Enable assertions")

SCALE = 10**10


@lru_cache(None)
def bounds(x, p, q):
    """Enclose x**(p/q) on [0,1]. Float is only a starting guess."""
    assert 0 <= x <= 1
    m = int(float(x) ** (p / q) * SCALE)
    a = x.numerator**p * SCALE**q
    b = x.denominator**p
    while m**q * b > a:
        m -= 1
    while (m + 1) ** q * b <= a:
        m += 1
    assert m**q * b <= a < (m + 1) ** q * b
    return F(m, SCALE), F(m + 1, SCALE)


def estimate(a, b, p, q, upper):
    # Positive expansion. u increases, 1-u and 1/K decrease.
    i = int(upper)
    x, y = (b, a) if upper else (a, b)
    U = bounds(x, p, q)[i]
    Q = bounds(1 - y, p, q)[i]
    R = bounds((1 - y) / (1 - y + y * y), p, q)[i]
    assert Q < 1
    return U * Q * (1 + Q * (Q + R) / (1 - Q))


def main():
    u = F(1, 16)
    assert estimate(u, u, 147, 128, False) > F(100001, 100000)
    print("Z(147/128, 1/16) > 1.00001")
    # For 0 < u <= a use Z <= 2 u^(sigma-1).
    a = F(1, 256)
    assert 2**229 < 256**34
    intervals = [(a, F(1))]
    count = 0
    depth = 0
    while intervals:
        l, r = intervals.pop()
        if estimate(l, r, 263, 229, True) < 1:
            count += 1
            depth = max(depth, (r - l).denominator.bit_length() - 1)
        else:
            assert r - l > F(1, 2**36)
            m = (l + r) / 2
            intervals.extend([(l, m), (m, r)])
    print("Z(263/229, u) < 1 on (0,1)")
    print("Certified subintervals after the initial tail:", count)
    print("Largest dyadic denominator exponent:", depth)
    print("147/128 < sigma* < 263/229")


if __name__ == "__main__":
    main()
