"""Certify nonvanishing of the leading Hankel determinants in rigidity.md."""

from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions")

q = 1000003
assert all(q % i for i in range(2, isqrt(q) + 1))
N = 501
terms = [
    {6: 3, 4: -3},
    {5: -12, 3: 12},
    {6: -24, 4: 24, 2: -18},
    {5: 48, 3: -24, 1: 12},
    {8: 16, 4: -24, 2: 8, 0: -3},
]
# Check the bivariate expansion by interpolation in each variable.
for p in range(1, 10):
    for x in range(10, 15):
        u = (p - x) * pow(4 * x * p, -1, q) % q
        J = (
            (p**2 - 1) * u**2
            - p**2 * pow(2, -1, q)
            + pow(8, -1, q)
            + (p**4 * pow(48, -1, q) - pow(768 * p**2, -1, q)) * pow(u**2, -1, q)
        )
        F = sum(w * x**d * p**j for d, row in enumerate(terms) for j, w in row.items())
        assert (F - 48 * p**2 * (p - x) ** 2 * x**2 * J) % q == 0

# p^j initially has constant term one.
a = [[1] + [0] * (2 * N) for j in range(9)]
for n in range(1, 2 * N):
    # Provisional coefficient, with p_n set to zero.
    for j in range(2, 9):
        a[j][n] = sum(a[1][i] * a[j - 1][n - i] for i in range(n)) % q
    v = sum(
        w * a[j][n - d] for d, row in enumerate(terms) if d <= n for j, w in row.items()
    )
    value = -v * pow(6, -1, q) % q
    for j in range(1, 9):
        a[j][n] = (a[j][n] + j * value) % q
assert a[1][:4] == [1, 0, 3, 6]
H = [a[1][i + 1 : i + N + 1] for i in range(N)]
H[0], H[1] = H[1], H[0]
for i in range(N):
    assert H[i][i], i
    inv = pow(H[i][i], -1, q)
    for j in range(i + 1, N):
        r, h = H[j], H[i]
        t = r[i] * inv % q
        r[i + 1 :] = [(x - t * y) % q for x, y in zip(r[i + 1 :], h[i + 1 :])]
print("All leading Hankel determinants nonzero from 2 through", N)
