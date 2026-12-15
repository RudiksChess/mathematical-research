"""Rational certificates for opposite survival regimes."""

from fractions import Fraction as F
from pressure import bounds, estimate

INDICES = [j for j in range(2, 25) if j != 6]
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23]


def order(j, p):
    power = 1
    while j % p == 0:
        power *= p
        j //= p
    return power - 1


def side(u, p, q, r, upper):
    z = 1 / (1 - u)
    mass = 1 / r
    b = 0
    E = dict.fromkeys(PRIMES, 0)
    for j in range(1, 25):
        b += z ** (j + 1)
        if j not in INDICES:
            continue
        t = bounds(1 / b, p, q)[int(upper)] * r ** order(j, 2)
        # Round outwards to keep denominators small.
        m = t * 10**10
        t = F(m.numerator // m.denominator + int(upper), 10**10)
        g = 1 + t + t**2 + t**3 + t**4
        mass *= g
        if u != 0:
            mean = (t + 2 * t**2 + 3 * t**3 + 4 * t**4) / g
            for prime in PRIMES:
                E[prime] += order(j, prime) * mean
    return mass, E


def lower():
    u = F(41, 1000)
    assert estimate(u, u, 106, 75, False) * side(u, 106, 75, F(1), False)[0] > F(
        1002, 1000
    )
    print("Unrestricted side alphabet: Z > 1.002 at 106/75.")
    u, r = F(9, 200), F(917, 1000)
    lo, E = side(u, 134, 95, r, False)
    _, U = side(u, 134, 95, r, True)
    assert F(998, 1000) < E[2] <= U[2] < F(9999, 10000)
    assert all(U[p] < F(9, 10) for p in PRIMES[1:])
    assert estimate(u, u, 134, 95, False) * lo > F(10005, 10000)
    assert F(10005, 10000) ** 500 * r > 1
    print("Tilted sum > 1.0005 at 134/95. 0.998 < E2 < 0.9999, odd means < 0.9.")
    print("Entropy margin positive by (1.0005)^500 * 0.917 > 1.")


def upper():
    r = F(11, 12)
    p, q = 127, 90
    a = F(1, 4096)
    assert (2 * side(F(0), p, q, r, True)[0]) ** q * a ** (p - q) < 1
    stack = [(a, F(1))]
    n = 0
    while stack:
        l, h = stack.pop()
        if estimate(l, h, p, q, True) * side(l, p, q, r, True)[0] < 1:
            n += 1
        else:
            assert h - l > F(1, 2**35)
            m = (l + h) / 2
            stack.extend([(l, m), (m, h)])
    print("Tilted sum < 1 at 127/90 on (0,1). Intervals after initial tail:", n)


if __name__ == "__main__":
    lower()
    upper()
