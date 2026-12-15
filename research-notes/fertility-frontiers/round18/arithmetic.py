"""Rational certificates for the smoothed projection and terminal costs."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions")


def tests():
    # Eulerian dispersion identity and the sign of the mixed partial term.
    checked = 0
    for k in range(1, 50):
        a = [1 + (j * j + k) % 23 for j in range(k + 1)]
        C = sum(a)
        G = sum(i * t for i, t in enumerate(a))
        J = sum(i * i * t for i, t in enumerate(a))
        assert C * J - G * G == sum(
            (j - i) ** 2 * a[i] * a[j] for j in range(k + 1) for i in range(j)
        )
        m = k // 2
        assert sum((m - r) * (2 * r - 1) ** 2 for r in range(1, m)) == (
            Q(m**2 * (m**2 - 1), 3) - Q(2 * m * (m**2 - 1), 3) + Q(m * (m - 1), 2)
        )
        checked += 1
    print("Dispersion and gap sums:", checked)
    # For m >= (k-1)/2, D >= m^4/3 (1-2/m)(1-1/m^2).
    k = 2050
    m = Q(k - 1, 2)
    D = (1 - Q(1, k)) ** 4 * (1 - 2 / m) * (1 - 1 / m**2) / 48
    assert 1 / (8 * D) < Q(604, 100)
    print("Uniform entropy coefficient below 6.04 for k >= 2050")


def finish(sigma, K, b, r, s, upper, Y, exponent):
    root = Q(isqrt(K * 10**12), 10**6)
    assert 1 / sigma + 5 / root < b
    assert Q(5, 2) / (K * root) < r
    assert 1 - Q(2 * 604, 250) / root - r - b > s
    print("sigma", sigma, "K", K, "b", b, "r", r, "log mass >", s)
    k = K
    while k > 2:
        d = (k - 1) // 2
        q = k - d
        assert k >= 2 * d + 1
        v = max(r * (k - 2 * d + 1) / (k - 2 * d), (b + k * r) / (q + 1))
        assert v > r
        b, r = b + d * v, v
        k = q
        print(
            "order",
            k,
            "ceil(1000*b)",
            -(-1000 * b // 1),
            "ceil(1000*r)",
            -(-1000 * r // 1),
        )
    assert r <= b < upper
    assert 2 * upper + 2 * s < Y
    assert exponent * Y < s
    print("order-two budget <", upper, "Y", Y, "verified exponent", exponent)


if __name__ == "__main__":
    tests()
    finish(
        Q(33, 25),
        3073,
        Q(8479, 10000),
        Q(15, 10**6),
        Q(648, 10000),
        11850,
        23800,
        Q(27, 10**7),
    )
    finish(
        Q(32, 25),
        4097,
        Q(8595, 10000),
        Q(1, 10**5),
        Q(648, 10000),
        16900,
        34000,
        Q(19, 10**7),
    )
    finish(
        Q(57, 40),
        2049,
        Q(8123, 10000),
        Q(27, 10**6),
        Q(809, 10000),
        6150,
        12320,
        Q(65, 10**7),
    )
