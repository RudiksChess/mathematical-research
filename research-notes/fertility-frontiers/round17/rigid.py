"""Exact tests of the two raw-moment divisors in rigid.md."""

from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt


def lift(p, s, d):
    return [e for j in p for e in (*range(2, j + s + 1), j + s + 1 + d)]


def moments(p):
    y = len(p)
    mu = Q(sum(p), y)
    return (mu, *(sum((x - mu) ** k for x in p) / y for k in (2, 3, 4)))


def resultant(f, g):
    # Bareiss determinant of the Sylvester matrix, two quartics.
    rows = [[0] * i + h + [0] * (3 - i) for h in (f, g) for i in range(4)]
    prev = sign = 1
    for k in range(7):
        pivot = next((j for j in range(k, 8) if rows[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            sign *= -1
        a = rows[k][k]
        for r in range(k + 1, 8):
            for col in range(k + 1, 8):
                u = rows[r][col] * a - rows[r][k] * rows[k][col]
                assert u % prev == 0
                rows[r][col] = u // prev
        prev = a
    return rows[-1][-1] * sign


def evaluate(h, x):
    a = 0
    for v in h:
        a = a * x + v
    return a


def test_resultants():
    cases = 0
    zeros = 0
    parents = [lift([0], x, d) for x in range(2, 16) for d in range(1 + (x >= 3))]
    parents += [lift(p, s, d) for p in parents[:7] for s, d in ((0, 0), (1, 1), (3, 0))]
    for p in parents:
        y = len(p)
        _, v, t, w = moments(p)
        for j in (0, 1):
            A = (v + 2 * j) * y**2
            B = t * y**3
            D = (w + j * (12 * v + 2)) * y**4
            assert all(e.denominator == 1 for e in (A, B, D))
            A, B, D = map(int, (A, B, D))
            for i in (0, 1):
                f = [1, 0, 6 * A + (24 * i - 1) * y * y, 4 * B, -3 * A * A]
                g = [6 * x for x in (A, 2 * B, D - 3 * A * A, -2 * A * B, A**3)]
                res = resultant(f, g)
                assert (res == 0) == (p == [2, 3] and j == i == 0)
                zeros += int(res == 0)
                for shift in range(6):
                    if shift == 1 - j:
                        continue
                    child = lift(p, shift, j)
                    c = len(child)
                    _, vc, tc, _ = moments(child)
                    m1 = 12 * c * c * (vc + 2 * i)
                    m2 = 24 * c**3 * tc
                    assert evaluate(f, c) == m1 * y**2
                    assert evaluate(g, c) == m2 * y**3
                    assert res % gcd(int(m1), int(m2)) == 0
                    cases += 1
    print("Resultants checked", 4 * len(parents), "exceptional zeros", zeros)
    print("Paired evaluations and divisor tests", cases)


def divisors(n):
    for i in range(1, isqrt(n) + 1):
        if n % i == 0:
            yield i
            if i * i != n:
                yield n // i


def test_exception(limit):
    # c odd. Recover both terminal shifts from L before checking variance.
    candidates = 0
    for c in range(5, limit + 1, 2):
        if c == 7:  # impossible second shift one in ordinary mode
            continue
        for b in divisors(c * c - 1):
            if b <= c or b * b >= 12 * c * c:
                continue
            k = (c * c - 1) // b
            for L in range(4, isqrt(81 * c) + 1):
                four_m = L * c - k
                if (four_m - 2 * b - 6) % 4 or (b * four_m - c * c - 6 * c - 1) % (
                    4 * c
                ):
                    continue
                s = (four_m - 2 * b - 6) // 4
                u = (b * four_m - c * c - 6 * c - 1) // (4 * c)
                if s < 0 or u < 0 or u == 1:
                    continue
                m = Q(four_m, 4)
                n = m * b / c
                vc = Q((c * c - 1) * (c * c + 3), 48 * c * c)
                tc = Q((c * c - 1) ** 2, 32 * c**3)
                var_c = (n * n - 1) / 12 + vc / 2 + tc / (3 * n) - vc**2 / (4 * n * n)
                for d in (0, 1):
                    if s == 1 - d:
                        continue
                    vb = Q(b * b - 1, 12) + 2 * d
                    var_b = (m * m - 1) / 12 + vb / 2 - vb**2 / (4 * m * m)
                    assert var_c != var_b, (b, c, L, s, d, u)
                    candidates += 1
    print("Exceptional family c <=", limit, "admissible shift tests", candidates)
    print("Equal variances in these tests", 0)


def test_raw():
    count = 0
    for b in range(2, 70):
        p = lift([0], b, 0)
        for s in range(10):
            for d in (0, 1):
                if s == 1 - d:
                    continue
                out = lift(p, s, d)
                assert 2 * len(out) % b == 0
                for k in (1, 2):
                    assert 24 * sum(x**k for x in out) % b == 0
                count += 1
    print("Short-side divisibility checks", count)


def test_doubled():
    for b in range(3, 32771):
        x = b * b
        both = 60 * (x - 1) * (x - 4)
        assert 960 * (x - 1) % gcd(x * x + 11 * x - 12, both) == 0
        assert 2592 % gcd(x * x + 35 * x - 12, both) == 0
    count = 0
    for y in range(2, 35):
        for s, j, t, i in product(range(4), (0, 1), range(3), (0, 1)):
            if s == 1 - j or t == 1 - i:
                continue
            out = lift(lift(lift([0], y, 0), s, j), t, i)
            assert 6 * len(out) % y == 0
            assert 24 * sum(out) % y == 0
            assert 120 * sum(x * x for x in out) % y == 0
            count += 1
    print("Three-step raw divisibilities checked", count)
    print("Doubled-start gcd checks in each final mode", 32768)


if __name__ == "__main__":
    test_raw()
    test_resultants()
    test_exception(500)
    test_doubled()
