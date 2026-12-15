"""Exact finite checks for rootadic.md. These do not test the limiting scales."""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import comb, gcd
from random import Random

from roots import join, lift, moments, seed


def check_lines(out):
    rng = Random(25)
    for p in (3, 5, 7):
        for w in range(8):
            for b in range(6):
                for h in (1, 2):
                    B = 8 * h
                    t = rng.randrange(2, p**B)
                    t += int(t % p == 0)
                    s = t * p**w
                    alpha = p ** rng.randrange(h) * rng.choice((1, -1))
                    for i in range(20):
                        x = rng.randint(-100, 100) * p ** (b + i * w) + rng.randrange(
                            31
                        )
                        y = x + p**b * alpha * (-s) ** i
                        modulus = p ** (b + i * w)
                        assert x % modulus == y % modulus
                        diff = (y // modulus - x // modulus) % p**B
                        assert diff == alpha * (-t) ** i % p**B
                        assert diff % p**h != 0
                        out["edge coordinates"] += 1


def check_walks(out):
    for p in (5, 7):
        B = 16
        h = B // 8
        modulus = p**B
        colors = list(range(2, 4 * p))
        colors = [t for t in colors if t % p]
        for first in (0, 9, 24):
            endpoints = {}
            for path in permutations(colors, 3):
                if len({t % p for t in path}) != 3:
                    continue
                for amplitudes in ((1, p, -1), (p, p, p)):

                    def end(ts, amplitudes=amplitudes, modulus=modulus, first=first):
                        return tuple(
                            sum(a * (-t) ** i for t, a in zip(ts, amplitudes)) % modulus
                            for i in range(first, first + 6)
                        )

                    x = end(path)
                    y = end(
                        [
                            t + p ** (B - 1) if a % p == 0 else t
                            for t, a in zip(path, amplitudes)
                        ]
                    )
                    assert x == y
                    code = tuple(sorted(t % (p ** (B - h)) for t in path))
                    assert endpoints.setdefault(x, code) == code
                    out["paired modular walks"] += 1


def check_thresholds(out):
    k, h = 12, 1
    B = 8 * h
    p = 3
    n = p**3
    groups = [(0, 1, 2), (5, 6, 7), (10, 11, 12)]
    rng = Random(20)
    vectors = [
        tuple(rng.randrange(p**6) * p ** (12 + 4 * i) for i in range(k + 1))
        for _ in range(n)
    ]
    points = defaultdict(list)
    for w in range(B):
        grid = []
        for J in groups:
            sizes = {}
            for b in range(80):
                cells = [tuple(x[i] % p ** (b + i * w) for i in J) for x in vectors]
                freq = Counter(cells)
                sizes[b] = [freq[cell] for cell in cells]
            grid.append(sizes)
        for u in range(n):
            for b in range(0, 72, h):
                levels = [
                    [
                        t
                        for t in (1, 2, 3)
                        if size[b + B][u] * p**t <= n < size[b][u] * p**t
                    ]
                    for size in grid
                ]
                for i, j in combinations(range(3), 2):
                    for a in levels[i]:
                        for d in levels[j]:
                            points[u, i, j, a, d].append((w, b))
    max_levels = 0
    for (_, i, j, _, _), hits in points.items():
        same = max(Counter(w for w, b in hits).values())
        max_levels = max(same, max_levels)
        assert same <= 8
        assert len({w for w, b in hits}) <= 1 + (8 * B) // k
        for (w, b), (v, a) in combinations(hits, 2):
            if w == v:
                continue
            for group in (groups[i], groups[j]):
                assert b - B - max(group) * (v - w) < a < b + B - min(group) * (v - w)
            assert k * (v - w) < 8 * B
            out["threshold comparisons"] += 1
    assert max_levels == 8
    out["maximum levels per threshold pair"] = max_levels


def order(poly, p):
    for i in range(len(poly)):
        if sum(c * comb(j, i) for j, c in enumerate(poly) if j >= i) % p:
            return i
    raise AssertionError("zero polynomial modulo p")


def check_nonunits(out):
    for p in (5, 11, 13):
        a = seed(p)
        for r in range(1, 8):
            a = join(a, seed(p))
            x = a
            assert order(x, p) == r + 1
            for t in range(r):
                b, d, m2 = moments(x, 2)
                n = b * m2 - d * d
                while (g := gcd(n, b)) > 1:
                    n //= g
                # Exclude the forbidden residue at every prime of N outside b.
                s = next(j for j in range(2, 1000) if gcd(b * j + d, n) == 1)
                x = lift(x, s)
                assert order(x, p) == r - t
                out["order drops"] += 1
            assert gcd(*moments(x, 1)) == 1
            out["unit endings"] += 1


def main():
    result = Counter()
    for group in (check_lines, check_walks, check_thresholds, check_nonunits):
        group(result)
    for name, count in sorted(result.items()):
        print(name, count)


if __name__ == "__main__":
    main()
