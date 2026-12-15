"""Test the digit construction with smaller feasible parameters.

The moduli used are pairwise coprime. Primality is unnecessary for this test.
"""

from math import comb, gcd, prod

from roots import join, lift

if not __debug__:
    raise SystemExit("Enable assertions")


def digit(poly, i):
    return sum(comb(j, i) * x for j, x in enumerate(poly) if j >= i)


def add(poly, n, value, m=1, sign=1):
    for j in range(n + 1):
        poly[2 + m * j] += value * comb(n, j) * sign ** (n - j)


def run(poly, k):
    for _ in range(k):
        poly = lift(poly, 0)
    return poly


def make(p, k, m):
    poly = [0, 0] + [1] * (2 * k * m + 3)
    weight = sum(run([0, 0, 1], k))
    add(poly, k, weight)
    for h in range(k + 1, 2 * k + 1):
        add(poly, h, p // (m**h), m)
        add(poly, h, m**h)
    remaining = p - sum(run(poly, k))
    assert remaining >= 0
    a, b = divmod(remaining, weight)
    poly[2] += a
    add(poly, k, b, sign=-1)
    assert min(poly[2:]) > 0 and sum(run(poly, k)) == p
    return poly


def jets(polys, k):
    result = [1] + [0] * k
    for poly in polys:
        b = [digit(poly, i) for i in range(k + 1)]
        result = [sum(result[j] * b[i - j] for j in range(i + 1)) for i in range(k + 1)]
    return result


def test(k, m):
    ps = (2**521 - 1, 2**1279 - 1, 2**2203 - 1)
    count = prod(ps)
    source = [make(p, k, m) for p in ps]
    runs = 0
    for seed in range(4):
        inputs = [p.copy() for p in source]
        target = [0, 1] + [(seed + 1) ** (i + 1) + i for i in range(2, k + 1)]
        for i in range(1, k + 1):
            offset = target[i] - jets([run(p, k) for p in inputs], i)[i]
            for p, poly in zip(ps, inputs):
                a, b = divmod(offset * pow(count // p, -1, p) % p, m ** (k + i))
                add(poly, k + i, a, m, -1)
                add(poly, k + i, b, 1, -1)
                assert poly[-1] == 1 and min(poly[2:]) >= 1
            outputs = [run(p, k) for p in inputs]
            assert all(
                sum(poly) == p and poly[2] == poly[3] for poly, p in zip(outputs, ps)
            )
            actual = jets(outputs, i)
            assert [a % count for a in actual] == target[: i + 1]
            assert gcd(actual[1], count) == 1
            runs += 1
        if k == 2:
            assert actual == [
                digit(join(join(*outputs[:2]), outputs[2]), i) for i in range(3)
            ]
    return runs


if __name__ == "__main__":
    for k, m in [(2, 32), (3, 100), (4, 400)]:
        print("Common lifts per local factor", k, "CRT corrections checked", test(k, m))
