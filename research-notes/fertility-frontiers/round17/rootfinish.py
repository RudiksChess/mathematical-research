"""Exact rational evaluation of the limiting budgets in rootfinish.md."""

from fractions import Fraction as F


def main():
    k = 400_000_000
    b = F(271, 1000)
    r = F(201, 8 * 10**12)
    print(" k         d          q         ceil(1000*b)       ceil(1000*r)")
    stages = 0
    while k > 2:
        d = (k - 1) // 2
        q = k - d
        if d >= 2:
            assert k >= 2 * d + 1
            v = max(r * (k - 2 * d + 1) / (k - 2 * d), (b + k * r) / (q + 1))
            assert v >= r and v * (k - 2 * d) >= r * (k - 2 * d + 1)
            assert v * (q + 1) >= b + k * r
        else:
            assert d == 1
            v = max(r * (k - 1) / (k - 2), r + b / k)
            assert v >= r and v * (k - 2) >= r * (k - 1)
            assert (v - r) * k >= b
        b, r = b + d * v, v
        print(
            f"{k:9} {d:9} {q:9} {int(-(-1000 * b // 1)):19} {int(-(-1000 * r // 1)):19}"
        )
        k = q
        stages += 1
    assert r <= b < 5 * 10**10
    Y = 15 * 10**10
    assert Y > 2 * 5 * 10**10 + F(34, 1000)
    assert F(16, 1000) / Y > F(1, 10**13)
    print("stages", stages)
    print("log count below", 5 * 10**10)
    print("guaranteed exponent at least 1/10^13")


if __name__ == "__main__":
    main()
