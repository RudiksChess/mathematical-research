"""Exact endpoint and finite-group checks for energy.md. Python 3.9+."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def tolerance(w, exponent, h):
    return 2 * h * w - (h - 1) * exponent


def endpoints():
    w = [F(1, 6), F(1, 5), F(1, 4), F(5, 17), F(3, 10), F(1, 2)]
    pieces = [
        lambda x: 3 * x / (2 - 3 * x),
        lambda x: 15 * x / (8 - 5 * x),
        lambda x: 10 * x * (1 + 2 * x) / (6 + 3 * x),
        lambda x: 30 * x / 13,
        lambda x: 3 * x / (1 + x),
    ]
    classical = [min(pieces[0](x), pieces[-1](x)) for x in w]
    assert min(tolerance(x, e, 4) for x, e in zip(w, classical)) == F(1, 5)
    print("Classical fourth-moment tolerance", F(1, 5))
    values = [pieces[0](w[0])]
    for j, fn in enumerate(pieces):
        assert fn(w[j]) == values[-1]
        values.append(fn(w[j + 1]))
    for h, answer in [
        (4, (F(11, 35), F(11, 35), F(70, 221))),
        (6, (F(30, 221), F(2, 9), F(30, 221))),
    ]:
        loss = [tolerance(x, e, h) for x, e in zip(w, values)]
        assert 2 * h > 3 * (h - 1) / (1 + w[-2]) ** 2
        out = min(loss), min(loss[:3]), min(loss[2:])
        assert out == answer
        print("CGL moment", h, "full, lower, upper", *(str(v) for v in out))


def checks():
    seen = 0
    for p, S in [(7, [1, 3, 5]), (11, [1, 2, 5, 8]), (31, [2, 7, 9, 12, 27])]:
        for r in (1, 2, 3):
            products = Counter(prod(x) % p for x in product(S, repeat=r))
            collisions = sum(v * v for v in products.values())
            # Product distribution of r independent quotients.
            quotients = Counter(a * pow(b, -1, p) % p for a, b in product(S, repeat=2))
            powers = Counter({1: 1})
            for _ in range(r):
                new = Counter()
                for u, m in powers.items():
                    for v, n in quotients.items():
                        new[u * v % p] += m * n
                powers = new
            assert powers[1] == collisions
            # Formal character sum on the cyclic group of order p-1.
            root = next(
                g
                for g in range(2, p)
                if len({pow(g, j, p) for j in range(p - 1)}) == p - 1
            )
            logs = {pow(root, j, p): j for j in range(p - 1)}
            poly = Counter()
            for j in range(p - 1):
                for v, n in powers.items():
                    poly[j * logs[v] % (p - 1)] += n
            # Evaluate at a primitive (p-1)-st root by reducing modulo Phi_{p-1}.
            phi = {
                7: [1, -1, 1],
                11: [1, -1, 1, -1, 1],
                31: [1, 1, 0, -1, -1, -1, 0, 1, 1],
            }[p]
            for i in range(p - 2, len(phi) - 2, -1):
                scale = poly[i]
                for j, coef in enumerate(phi):
                    poly[i - len(phi) + 1 + j] -= scale * coef
            assert all(poly[j] == 0 for j in range(1, p - 1))
            assert poly[0] == (p - 1) * collisions
            seen += 1
    print("Orthogonality checks", seen)


if __name__ == "__main__":
    endpoints()
    checks()
