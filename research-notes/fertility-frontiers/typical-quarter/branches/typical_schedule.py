"""Reuse the exact schedule of large/review.py with the new inventory exponent."""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions")


def check():
    # Bonferroni sign and count of excess vanishing-order chains.
    for m in range(1, 51):
        for j in range(1, 20, 2):
            assert sum((-1)**i * comb(m, i) for i in range(j + 1)) == -comb(m - 1, j)
    assert 2 - 12 * Q(1, 4) < 0
    assert 341 + 12 + 120 + 8 * sum(j + 1 for j in range(2, 151)) < 10**6
    # Exponents of log T in the private-prime argument.
    n, r, M, Z, k0 = 100, -100, -40, -70, -20
    assert r < Z < M < k0 < -1 and n > 2
    assert Q(1 - 2*k0, 3) > 4
    sigma, eps = Q(53, 34), Q(1, 10**5)
    assert 2400 / sigma / 2**120 < eps and 800 / sigma < 600

    # Keep exact rational bounds through the transition at order 200.
    eta = 1 + Q(1, 10**7)
    N = 200
    caps = {i: (1 + Q(3072, 2**40)) / (1 - 4*eta/(i+1))
            for i in range(N, N+3)}
    v = {N+1: 4*eta*caps[N+1]/((N+1)*(N+2)) + Q(1, 2**30*(N+1))}
    positions, positive, margins = [], [], {}
    for k in range(N, 2, -1):
        m = Q(k*(k+1), 4)
        r = v[k+1]
        position = r * Q(k-1, k-2)
        triple = 4 <= k <= 197
        cap = caps[k + (3 if triple else 2)]
        v[k] = eta * max(position, cap/m)
        assert (k-2)*v[k] > (k-1)*r and m*v[k] > cap
        if position >= cap/m:
            positions.append(k)
        if triple:
            s, t = v[k+2], v[k+3]
            assert v[k] > r > s > t > 0
            gain = min(r, 2*(r-s))
            loss = max(0, 2*r-s-(k-3)*(v[k]-r)-gain)
            if loss:
                positive.append((k, loss))
            margins[k] = s-t-loss
            assert loss < s-t
        caps[k-1] = caps[k] + v[k]

    A, S, Y = Q("2.6616"), Q(".35846"), Q("5.6819")
    alpha, c = Q(".063087"), Q(".01577")
    theta, delta = Q(".063083"), Q(".063085")
    lam, e = Q(".499999"), Q(".0000001")
    budget = 1/sigma + eps + caps[2] - 1
    assert budget < A and v[3] < A and 1-1/sigma-2*eps > S
    assert 2*A + S < Y and 4*c < theta < delta < alpha < S/Y
    assert 2*(lam+e) < 1 and theta*lam*(1-lam-e) > c
    print("orders governed by position", positions)
    print("positive third-bin exponents in millionths (rounded up)",
          [(k, -(-z*10**6//1)) for k, z in positive])
    print("smallest earliest-lift margin in billionths (rounded down)",
          min(margins.values()) * 10**9 // 1)
    print("count budget in millionths (rounded up)", -(-budget * 10**6 // 1))
    print("relative duplicate exponent margin", Y-2*A-S)
    print("dyadic exponent", alpha, "typical coefficient", c)


if __name__ == "__main__":
    check()
