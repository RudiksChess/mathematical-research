"""Rational sieve margins and finite checks of the quarter argument."""

from fractions import Fraction as F
from math import gcd, prod


def log_bounds(x):
    t = (x - 1) / (x + 1)
    assert 0 <= t < 1
    s = sum(2 * t ** (2 * j + 1) / (2 * j + 1) for j in range(30))
    return s, s + 2 * t**61 / (61 * (1 - t * t))


b, v = F(31, 50), F(2, 5)
l = b / 4
assert 1 < (b - v) / l and (b - l) / l == 3
margin = log_bounds(F(3))[0] - (
    log_bounds(v / l)[1] - (b / v - 1) * log_bounds((b - l) / (b - v))[0]
) / (3 - 1 / v)
assert margin > F(25, 1000) and 2 * margin / b > F(7, 100)
print("margin exceeds", int(10**6 * margin), "/ 1000000")
u, w = F(495, 1000), F(1, 8)
assert u + w == b and u > v
assert (u - F(1, 2)) / 2 == F(-1, 400)
assert F(5, 8) - 1 + u / 2 + w == F(-1, 400)
print("both bilinear savings before truncation: 1/400")

N = 500000
spf = list(range(N + 1))
for p in range(2, int(N**0.5) + 1):
    if spf[p] == p:
        for j in range(p * p, N + 1, p):
            spf[j] = min(spf[j], p)


def factors(n):
    while n > 1:
        yield spf[n]
        n //= spf[n]


# For squarefree n the sign of lambda_X*w follows by exponentiating
# X^(2*(3-r)) prod(p)^5 > (2X)^5 over the r small factors.
seen = [0, 0, 0, 0]
for x in (100, 1000, 10000, 250000):
    for n in range(x + 1, 2 * x):
        P = list(factors(n))
        if P[0] ** 200 < x**31 or len(set(P)) < len(P):
            continue
        S = [p for p in P if p**5 < x**2]
        plus = x**6 * prod(S) ** 5 > (2 * x) ** 5 * x ** (2 * len(S))
        if plus:
            assert len(P) == 1 or (len(P) == 2 and min(P) ** 5 > x)
        if len(P) == 1:
            assert plus
        seen[min(len(P), 3)] += 1
print("sifted squarefree cases, one, two, three or more factors:", *seen[1:])
assert all(seen[1:])

checks = 0
for q in (5 * 11, 11 * 13, 5 * 13 * 17):
    for K in (3, 7, 15):
        for V in (4, 8, 16):
            pairs = [
                (h, v)
                for h in range(1, K + 1)
                for v in range(1, V + 1)
                if gcd(v, q) == 1
            ]
            diag = 0
            total = 0
            for h, v in pairs:
                for k, w in pairs:
                    diff = h * w - k * v
                    if diff == 0:
                        diag += 1
                    else:
                        total += sum(
                            d
                            for d in range(1, gcd(diff, q) + 1)
                            if gcd(diff, q) % d == 0
                        )
                    assert gcd(diff, q) == gcd(h * pow(v, -1, q) - k * pow(w, -1, q), q)
                    checks += 1
            tau = sum(q % d == 0 for d in range(1, q + 1))
            multiplicity = max(
                sum(h * v == a for h, v in pairs) for a in range(1, K * V + 1)
            )
            assert diag <= K * V * multiplicity
            assert total <= 2 * (K * V * multiplicity) ** 2 * tau
print("completed-phase pairs:", checks)
