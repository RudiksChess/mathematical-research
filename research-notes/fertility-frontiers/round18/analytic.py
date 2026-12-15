"""Exact entropy certificates for the larger side-factor alphabets. Python 3.9+."""

from fractions import Fraction as Q
from math import prod

if not __debug__:
    raise SystemExit("Enable assertions")

SCALE = 10**12
LENGTH, SHIFT, MULT = 150, 300, 8


def down(x):
    return Q(int(SCALE * x), SCALE)


def enclosure(x, sigma, tilt=Q(1)):
    """Return endpoints for tilt * x**(-sigma), with x >= 1."""
    assert x >= 1 and 0 < tilt <= 1
    a, b = sigma.numerator, sigma.denominator
    lhs = x.numerator**a
    rhs = x.denominator**a * SCALE**b
    m = int(float(x) ** -float(sigma) * SCALE)
    while m**b * lhs > rhs:
        m -= 1
    while (m + 1) ** b * lhs <= rhs:
        m += 1
    assert m**b * lhs <= rhs < (m + 1) ** b * lhs
    return down(tilt * m / SCALE), down(tilt * (m + 1) / SCALE) + Q(1, SCALE)


def order(j, p):
    v = 1
    while j % (p * v) == 0:
        v *= p
    return v - 1


def certify(sigma, u, both, tau):
    z = 1 / (1 - u)
    shifts = {}
    for d in range(1 + both):
        shifts[d] = {
            s: enclosure(z ** (s + 1) * (1 + u * u * z) ** d / u, sigma)
            for s in range(d, SHIFT + 1)
            if d or s != 1
        }
        assert sum(s * x for s, (x, y) in shifts[d].items()) > 3 * sum(
            y for x, y in shifts[d].values()
        )
    factors = {}
    for j in range(2, LENGTH + 1):
        tilt = prod(t ** order(j, p) for p, t in tau.items())
        factors[j] = enclosure(z**2 * (z**j - 1) / (z - 1), sigma, tilt)

    def endpoint(i):
        # Joint law of (mode, m2, m3) before normalization.
        w = {d: sum(v[i] for v in vals.values()) for d, vals in shifts.items()}
        joint = {
            (d, a, b): w[d] * factors[2][i] ** a * factors[3][i] ** b
            for d in shifts
            for a in range(MULT + 1)
            for b in range(MULT + 1)
            if d * a * b == 0
        }
        total = sum(joint.values())
        nums = {j: sum(k[j - 1] * v for k, v in joint.items()) for j in (2, 3)}
        dens = {2: total, 3: total}
        for j in range(4, LENGTH + 1):
            terms = [factors[j][i] ** m for m in range(MULT + 1)]
            nums[j] = sum(m * v for m, v in enumerate(terms))
            dens[j] = sum(terms)
            if i == 0:
                total = down(total * dens[j])
        return nums, dens, total

    low, dlow, zmin = endpoint(0)
    high, dhigh, _ = endpoint(1)
    primes = [p for p in range(2, LENGTH + 1) if all(p % h for h in range(2, p))]
    assert set(tau) <= set(primes)
    floors, upper = {}, {}
    for p in primes:
        indices = range(p, LENGTH + 1, p)
        lo = sum(order(j, p) * low[j] / dhigh[j] for j in indices)
        hi = sum(order(j, p) * high[j] / dlow[j] for j in indices)
        assert 0 <= lo <= hi < 1
        upper[p] = int(100000 * hi) + 1
        if p in tau:
            floors[p] = int(1000 * lo)
    ratio = zmin**1000 / prod(tau[p] ** floors[p] for p in tau)
    assert ratio > 1
    print(f"sigma={sigma}, u={u}, modes={list(shifts)}, primes={len(primes)}")
    print("Lower bound for Z:", zmin)
    print("Lower bounds for 1000 E_p:", floors)
    print(
        "Strict upper bounds for 100000 E_p (five largest):",
        sorted(upper.items(), key=lambda item: -item[1])[:5],
    )
    print("Z^1000 / product(tau_p^floor_p) >=", Q(int(1000 * ratio), 1000))


if __name__ == "__main__":
    certify(
        Q(33, 25), Q(1, 50), False, {2: Q(782, 1000), 3: Q(913, 1000), 5: Q(987, 1000)}
    )
    certify(Q(57, 40), Q(37, 1000), True, {2: Q(885, 1000), 3: Q(992, 1000)})
