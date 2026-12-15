"""Exact checks for prime-power recovery and the matched unit reference."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm

from roots import join, lift, moments, units

if not __debug__:
    raise SystemExit("Enable assertions")


def value(p, x, mod):
    t = 0
    for c in reversed(p):
        t = (x * t + c) % mod
    return t


def factors(n):
    p = 2
    while p * p <= n:
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        if v:
            yield p, v
        p += 1
    if n > 1:
        yield n, 1


def res(a, b):
    """Sylvester determinant with integral fraction-free elimination."""
    m, n = len(a) - 1, len(b) - 1
    rows = [
        [0] * i + list(c) + [0] * (l - i - 1)
        for c, l in [(a, n), (b, m)]
        for i in range(l)
    ]
    prev = sign = 1
    for j in range(m + n - 1):
        if not rows[j][j]:
            z = next((k for k in range(j + 1, m + n) if rows[k][j]), None)
            if z is None:
                return 0
            sign = -sign
            rows[j], rows[z] = rows[z], rows[j]
        cur = rows[j][j]
        for k in range(j + 1, m + n):
            f = rows[k][j]
            for i in range(j + 1, m + n):
                num = cur * rows[k][i] - f * rows[j][i]
                assert num % prev == 0
                rows[k][i] = num // prev
        prev = cur
    return rows[-1][-1] * sign


def hensel(poly, p, v, k):
    d = moments(poly, 1)[1]
    pv = p**v
    x = 1
    assert sum(poly) % pv == 0 and d % p
    mod = pv
    while mod < pv ** (k + 1):
        rem = value(poly, x, mod * p)
        x += mod * ((-rem // mod) * pow(d, -1, p) % p)
        mod *= p
        assert x % pv == 1 and value(poly, x, mod) == 0
    return x, mod


def test_private():
    start = (0, 0, 1, 1)
    seed = [start] + [lift(start, s) for s in (0, 2, 3, 4, 5)]
    seed = [a for a in seed if units(moments(a, 1))]
    checked = lifted = overlap = 0
    for s in (25, 26, 27, 30, 31):
        qs = [lift(a, s) for a in seed]
        qs = [a for a in qs if units(moments(a, 1))]
        for a, b in combinations(qs, 2):
            det = abs(res(a[2:], b[2:]))
            assert det > 0
            checked += 1
            for p, v in factors(sum(a)):
                x, mod = hensel(a, p, v, 4)
                # Every simultaneous congruence forces the corresponding
                # divisor of the determinant, even when the counts differ.
                g = gcd(value(b, x, mod), mod)
                assert det % g == 0
                overlap += int(g > 1)
                lifted += 1
    # Two actual lifts with shared small primes, and some private prime powers.
    sample = [lift(start, s) for s in range(2, 50)]
    sample = [a for a in sample if units(moments(a, 1))]
    checks = 0
    for a, b in combinations(sample, 2):
        if gcd(sum(a), sum(b)) == 1:
            continue
        for p, v in factors(sum(a)):
            if sum(b) % p == 0:
                continue
            x, mod = hensel(a, p, v, 6)
            assert value(b, x, p) != 0
            assert value(join(a, b), x, mod) == 0
            checks += 1
    assert checks and overlap and checked
    print("Nonzero Sylvester determinants:", checked)
    print("Root evaluations and nontrivial common divisors:", lifted, overlap)
    print("Private powers with other primes shared:", checks)


def phi(n):
    return sum(gcd(j, n) == 1 for j in range(n))


def test_reference():
    # The small primes need only be coprime to the auxiliary counts.
    pairs = [(a * b, a + b) for a, b in combinations((3, 5, 7, 11), 2)]
    qs = (13, 17, 19, 13 * 17, 13 * 19)
    tests = shared = 0
    for (a, d), (b, e), q, r in product(pairs, pairs, qs, qs):
        g, h = gcd(a, b), gcd(q, r)
        hq = q * d + a * ((q * q + 6 * q + 1) // 4)
        hr = r * e + b * ((r * r + 6 * r + 1) // 4)
        assert gcd(hq, a * q) == gcd(hr, b * r) == 1
        comp = (hq - hr) % gcd(a * q, b * r) == 0
        assert comp == ((a - b) % h == 0 and (q * d - r * e) % g == 0)
        if comp and h > 1:
            shared += 1
        # Enumerate the reference test on the progression of one fixed class.
        steps = lcm(a * q, b) // (a * q)
        count = sum(gcd(hq + j * a * q, b) == 1 for j in range(steps))
        assert F(count * b, steps * phi(b)) == F(g, phi(g))
        assert F(phi(lcm(a, b)) * a * b, lcm(a, b) * phi(a) * phi(b)) == F(g, phi(g))
        tests += 1
    assert shared > 0
    print("Matched CRT reference comparisons and shared-auxiliary hits:", tests, shared)


if __name__ == "__main__":
    test_private()
    test_reference()
