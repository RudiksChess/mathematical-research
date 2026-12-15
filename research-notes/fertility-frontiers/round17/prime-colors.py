"""Exact arithmetic controls for prime-colors.md. Python 3.9+."""

from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod


def primes(a):
    p = 2
    out = set()
    while p * p <= a:
        while a % p == 0:
            out.add(p)
            a //= p
        p += 1
    if a > 1:
        out.add(a)
    return out


def phi(a):
    return int(a * prod(F(p - 1, p) for p in primes(a)))


def box():
    checked = 0
    for g in range(1, 41):
        for a in range(1, g + 1):
            if gcd(g, a) != 1:
                continue
            shortest2 = min(
                i * i + j * j
                for i in range(g + 1)
                for j in ((a * i) % g, (a * i) % g - g)
                if i or j
            )
            for r, s in ((1, 1), (2, 3), (4, 2), (6, 10)):
                # r|x, s|y, y=a*x mod g. Effective index via image of
                # (u,v) -> a*r*u-s*v modulo g.
                delta = r * s * g // gcd(g, r, s)
                for b in (1, 5, 17, 38):
                    count = sum(
                        (y - a * x) % g == 0
                        for x in range((b // r + 1) * r, 2 * b + 1, r)
                        for y in range((b // s + 1) * s, 2 * b + 1, s)
                    )
                    error = F(count) - F(b * b, delta)
                    assert error**2 * shortest2 <= 36 * b * b
                    checked += 1
    print("Lattice index and box controls:", checked)


def moments():
    bases = (11, 12, 14, 15, 16, 18, 20)
    records = [(b, d) for b in bases for d in (1, b - 1)]
    aux = [q for q in range(21, 41) if gcd(q, 6) == 1]
    assert 25 in aux and 35 in aux
    labels = sorted(set().union(*(primes(i) for i in bases + tuple(aux))) - {2, 3})
    factors = {a: primes(a) - {2, 3} for a in bases + tuple(aux)}
    colors = [
        {p for p, bit in zip(labels, bits) if bit}
        for bits in product((0, 1), repeat=len(labels))
    ]
    W = sum(F(1, b) for b, _ in records)
    V = sum(F(1, q) for q in aux)
    entries = [(b, d, q) for b, d in records for q in aux if gcd(b, q) == 1]
    classes = {}
    for i in entries:
        b, d, q = i
        r = (q * d + b * ((q * q + 6 * q + 1) // 4)) % (b * q)
        assert gcd(r, b * q) == 1
        classes[i] = r, b * q
    for blue in colors:
        chosen = [
            classes[b, d, q]
            for b, d, q in entries
            if factors[b] <= blue and not factors[q] & blue
        ]
        assert len(chosen) == len(set(chosen))

    def color_mean(b, c, q=1, r=1):
        blue = (primes(b) | primes(c)) - {2, 3}
        red = primes(q) | primes(r)
        weight = 2 ** sum(len(primes(a) - {2, 3}) for a in (b, c, q, r))
        observed = F(
            weight * sum(blue <= v and not red & v for v in colors), len(colors)
        )
        expected = 2 ** len((primes(gcd(b, c)) - {2, 3}) | primes(gcd(q, r)))
        assert observed == (expected if gcd(b * c, q * r) == 1 else 0)
        return observed

    g2 = fg = f2 = F(0)
    tests = 0
    for (b, d), (c, e) in product(records, repeat=2):
        g = gcd(b, c)
        period = lcm(b, c)
        frac = F(sum(gcd(x, b * c) == 1 for x in range(period)), period)
        assert frac * F(b * c, phi(b) * phi(c)) == F(g, phi(g))
        g2 += color_mean(b, c) * frac / (W * W * phi(b) * phi(c))
    for i in entries:
        b, d, q = i
        u, a = classes[i]
        for c, e in records:
            mean = color_mean(b, c, q)
            if not mean:
                continue
            g = gcd(b, c)
            period = lcm(a, c)
            frac = F(sum(gcd(x, c) == 1 for x in range(u, period, a)), period)
            assert frac * F(a * c, phi(c)) == F(g, phi(g))
            fg += mean * frac / (W * W * V * phi(c))
        for j in entries:
            c, e, r = j
            mean = color_mean(b, c, q, r)
            if not mean:
                continue
            v, a2 = classes[j]
            g, h = gcd(b, c), gcd(q, r)
            period = lcm(a, a2)
            frac = F(sum(x % a2 == v for x in range(u, period, a)), period)
            match = (q * d - r * e) % g == 0 and (b - c) % h == 0
            assert frac * (a * a2) == (g * h if match else 0)
            f2 += mean * frac / (W * W * V * V)
            tests += int(match and b != c and h > 1 and q != r)
    assert tests and 0 < fg <= g2 and f2 - 2 * fg + g2 >= 0
    print("Colorings, product classes:", len(colors), len(classes))
    print("Compatible nontrivial h>1 pairs with distinct bases and auxiliaries:", tests)
    print("CRT moments G^2, FG, F^2:", g2, fg, f2)


if __name__ == "__main__":
    box()
    moments()
