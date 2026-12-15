"""Exact finite checks of the product and projection calculations."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd

if not __debug__:
    raise SystemExit("Enable assertions for the certificate checks.")


def join(a, b):
    return tuple(
        sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(min(len(a), len(b)))
    )


def power_z(s, k):
    a = [1]
    for i in range(1, k + 1):
        a.append(a[-1] * (s + i - 1) // i)
    return tuple(a)


def lift(a, s):
    k = len(a) - 1
    padded = join(a, power_z(s, k))
    out = join(padded[1:], power_z(1, k - 1))
    H, D, E = a[:3]
    N = 2 * H * E - D * (D + H)
    b = D + s * H
    assert out[0] == b and 2 * H * out[1] == b * b + 3 * H * b + N
    return out


def seed(a, k):
    # Standard polynomial L(z^(h-1)+z^h) at odd count a.
    h = (a + 1) // 2
    raw = tuple(x + y for x, y in zip(power_z(h - 1, k + 1), power_z(h, k + 1)))
    result = lift(raw, 0)
    assert result[0] == a and gcd(*result[:2]) == 1
    return result


def cumulants(a):
    H = a[0]
    moments = [Q(1)]
    values = []
    for d in range(1, len(a)):
        # Taylor derivative of (1-exp(-v))^i at zero.
        val = sum(
            a[i] * sum((-1) ** j * comb(i, j) * (-j) ** d for j in range(i + 1))
            for i in range(1, d + 1)
        )
        moments.append(Q(val, H))
        c = moments[d] - sum(
            comb(d - 1, j - 1) * values[j - 1] * moments[d - j] for j in range(1, d)
        )
        assert H**d % c.denominator == 0
        values.append(c)
    return tuple(values)


def recover(a, b):
    total = join(a, b)
    A, B = a[0], b[0]
    assert gcd(A, B) == gcd(*total[:2]) == 1
    cc = cumulants(total)
    for x, y, i in [(A, B, a), (B, A, b)]:
        local = cumulants(i)
        for d, c in enumerate(cc, 1):
            modulus = x**d
            num = c * (A * B) ** d
            v = (num.numerator * pow(y**d, -1, modulus)) % modulus
            assert Q(v, modulus) == local[d - 1] % 1
    return total


def normalize(a):
    return join(a, power_z(-(a[1] // a[0]), len(a) - 1))


def test():
    counts = [5, 11, 13, 17, 19, 23]
    for k in (3, 4, 5, 6, 7):
        base = [seed(x, k + 1) for x in counts]
        reps = [recover(a, b) for a, b in combinations(base, 2)]
        assert len({x[0] for x in reps}) == len(reps)
        R = 2 * (max(counts) + 3)
        x = max(p[0] for p in reps)
        M = 100 * R
        while M**k < (100 * R) ** k * x * x:
            M += 1
        outputs = []
        records = set()
        for p in reps:
            H, D, E = p[:3]
            N = 2 * H * E - D * (D + H)
            s = M - D // H
            for _ in range(4):
                while gcd(s * H + D, 2 * N) > 1:
                    s += 1
                a = lift(p, s)
                assert M * H <= a[0] <= 2 * M * H and gcd(*a[:2]) == 1
                key = normalize(a)
                assert key not in records
                records.add(key)
                outputs.append(a)
                s += 1
        pairs = 0
        for a, b in combinations(outputs, 2):
            if gcd(a[0], b[0]) == 1:
                recover(a, b)
                pairs += 1
        print(
            "order",
            k,
            "products",
            len(reps),
            "shifts",
            len(outputs),
            "coprime pairs decoded",
            pairs,
        )


def potential():
    # Upper bound for Section 4's coefficients by squaring nonnegative terms.
    # 2(1+sqrt(k-1))/k <= 5/sqrt(k).
    for k in range(2, 10001):
        assert 4 * (1 + k - 1 + 2 * k) <= 25 * k
        assert Q(1, k - 1) <= Q(2, k)

    print("One-step potential and width inequalities checked through order 10000.")


if __name__ == "__main__":
    test()
    potential()
