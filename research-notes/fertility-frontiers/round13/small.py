"""Exact small-ratio certificate. Run with python3 -B small.py."""
from fractions import Fraction as Q

from ordering import lift, moments, mu, small

if not __debug__:
    raise SystemExit("Run without -O")

alpha = Q(10758, 100000)
assert alpha**2 < Q(5, 432)
cases = [(mu(P), lift(P)) for P in small]
cases += [(Q(y), lift({0: 1}, y, d)) for y, d in ((2, 0), (3, 0), (3, 1))]
assert len(cases) == 25
assert len({(y, tuple(sorted(U.items()))) for y, U in cases}) == 25

# For z >= 10, n0 = z/2 suffices.
assert Q(5, 4) + 1 + Q(4, 60) + (5 + Q(8, 10) + Q(55, 100)) / 6 < 4
assert (alpha - Q(1, 48) - Q(1, 24)) * 100 > 4 + Q(5, 144)

exceptions = []
total = 0
for y, U in cases:
    g, v0, t0, w0 = moments(U)
    assert 2 <= y < Q(7, 2) and g >= Q(5, 2)
    assert v0 <= 3 and 0 <= t0 <= 4 and w0 <= 17
    for b in range(10):
        z = g + b
        if z >= 10:
            break
        for j in (0, 1):
            if b < j or (b == 1 and j == 0):
                continue
            V = lift(U, b, j)
            h, v, t, _ = moments(V)
            v1, w1 = v0 + 2 * j, w0 + j * (12 * v0 + 2)
            B = z - v1 / z
            assert 4 * z * t == B**2 * v1 + 2 * B * t0 + w1 - v1**2
            assert v == (z**2 - 1) / 12 + v1 / 2 + t0 / (3 * z) - (v1 / (2 * z))**2
            assert t >= 0
            for i in (0, 1):
                total += 1
                Y = y * z
                n0 = h + i
                L = alpha * Y * n0 - n0**2 / 12 - Q(5, 144)
                R = v / 2 + i + t / (3 * n0)
                if L <= R:
                    exceptions.append((y, b, j, i, Y, h, v, t))
assert total == 608
assert exceptions == [
    (2, 0, 0, 1, 5, Q(14, 5), Q(14, 25), Q(18, 125)),
    (2, 1, 1, 1, 7, Q(25, 7), Q(96, 49), Q(450, 343)),
]
print("Small-ratio cases:", len(cases))
print("Comparisons for z < 10:", total)
print("Exceptions (y, b, j, i, Y, mean, variance, third centered moment):")
for row in exceptions:
    print(" ".join(map(str, row)))

off_diagonal = []
diagonal = []
for y, b, j, i, Y, h, v, t in exceptions:
    for x in range(2, int(Y) + 1):
        for d in range(1 + (x >= 3)):
            short_mean = Q(x + 3, 2) + Q(d, x)
            if x == Y:
                delta = h - short_mean
                assert delta.denominator != 1
                diagonal.append((x, d, delta))
                continue
            k0 = Q(x * x - 1, 24) + Q(d, 2) * (1 - Q(1, x * x))
            assert 6 * k0 <= Q((x + 3)**2, 4)
            for w in (1, 2):
                n = h + w
                L = 5 * k0 / 6 + ((Y / x)**2 - 1) * n**2 / 12
                R = v / 2 + i + t / (3 * n)
                if L > R:
                    break  # Every larger shift works too.
                c = Y * n / x - short_mean
                assert c.denominator != 1
                off_diagonal.append((Y, x, d, w, c))
            else:
                raise AssertionError("No bound for the infinite tail")
assert off_diagonal == [(5, 4, 0, 1, Q(5, 4)), (7, 6, 0, 1, Q(5, 6))]
print("Impossible shifts (Y, x, d, w, c):")
for row in off_diagonal:
    print(" ".join(map(str, row)))
print("Diagonal obstructions (Y, d, c-w):")
for row in diagonal:
    print(" ".join(map(str, row)))
