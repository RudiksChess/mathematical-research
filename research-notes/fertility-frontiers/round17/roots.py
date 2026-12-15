"""Small exact checks for the proof in roots.md. No external dependencies."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, gcd
from random import Random


def join(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for i, y in enumerate(b):
            c[i + j] += x * y
    return tuple(c)


def lift(p, s):
    # z^j contributes the complete exponent interval [2, j+s+1].
    rev = [0] * (len(p) + s + 1)
    partial = 0
    for i in range(len(p) + s - 1, 0, -1):
        if i >= s:
            partial += p[i - s]
        rev[i + 1] = partial
    return tuple(rev)


def moments(p, k):
    return tuple(sum(a * j**i for j, a in enumerate(p)) for i in range(k + 1))


def image(x, s):
    return tuple(a - x[0] * (-s) ** i for i, a in enumerate(x) if i)


def units(x):
    return gcd(x[0], x[1]) == 1


def seed(p):
    assert p == 5 or p >= 9
    w = (p - 1) // 2
    return lift((0,) * w + (1, 1), 0)


def check_lifts(counts):
    primes = [5, 11, 13, 17, 19, 23, 29, 31, 37]
    families = [join(seed(p), seed(q)) for p, q in combinations(primes, 2)]
    for k in range(3, 11):
        inputs = list(families)
        for s in range(2, 18):
            # Signed polynomial agrees with z^(-s) at one through order k.
            # Splitting the signs creates a positive-control collision.
            v = [
                sum(
                    (-1) ** j * comb(s + j - 1, j) * comb(j, i) * (-1) ** (j - i)
                    for j in range(i, k + 1)
                )
                for i in range(k + 1)
            ]
            pair = [tuple(max(0, sign * a) for a in v) for sign in (1, -1)]
            assert moments(pair[0], k) != moments(pair[1], k)
            assert moments(lift(pair[0], s), k - 1) == moments(lift(pair[1], s), k - 1)
            counts["constructed collisions"] += 1
            y_to_output, output_to_y = {}, {}
            for j, p in enumerate(inputs + pair):
                x = moments(p, k)
                y = image(x, s)
                z = moments(lift(p, s), k - 1)
                assert output_to_y.setdefault(z, y) == y
                assert y_to_output.setdefault(y, z) == z
                b, d, u = x[:3]
                assert z[0] == b * s + d
                n = b * u - d * d
                assert 2 * b * z[1] == z[0] ** 2 + 3 * b * z[0] + n
                if j < len(inputs):
                    assert units(x) and n > 0
                    if gcd(2 * n, z[0]) == 1:
                        assert units(z)
                        counts["unit tests"] += 1
                counts["line images"] += 1
        records = inputs
        for j in range(k, 2, -1):
            options = []
            for s in range(5, 25):
                projected = {}
                for p in records:
                    t = lift(p, s)
                    u = moments(t, j - 1)
                    if units(u):
                        projected[u] = t
                options.append((len(projected), s, list(projected.values())))
            _, _, records = max(options, key=lambda z: (z[0], -z[1]))
            assert records
        counts["surviving common-shift records"] += len(records)


def check_walks(counts):
    # Six consecutive moments separate sums of three distinct powers.
    for first in (0, 5, 18):
        seen = {}
        for directions in permutations(range(16, 25), 3):
            for signs in ((1, 1, 1), (1, -1, 1), (-1, 2, -3)):
                endpoint = tuple(
                    sum(a * t**i for t, a in zip(directions, signs))
                    for i in range(first, first + 6)
                )
                code = tuple(sorted(zip(directions, signs)))
                assert seen.setdefault(endpoint, code) == code
                counts["walks"] += 1


def check_crossings(counts):
    # Here threshold t is an integer bit count. R >= t iff cell size <= N/2^t.
    rng = Random(404)
    k, h, n = 8, 3, 64
    groups = [(0, 1, 2), (6, 7, 8)]
    vectors = [
        tuple(rng.randrange(1 << (12 + 4 * i)) for i in range(k + 1)) for _ in range(n)
    ]
    crossings = defaultdict(list)
    for j in range(8, 57):
        w = Fraction(j, 8)
        masks = []
        for group in groups:
            sizes = {}
            for b in range(-36, 40, h):
                cells = [
                    tuple(x[i] >> max(0, (8 * b + i * j) // 8) for i in group)
                    for x in vectors
                ]
                frequency = Counter(cells)
                sizes[b] = [frequency[cell] for cell in cells]
            masks.append(sizes)
        for x in range(n):
            for b in range(-30, 40, h):

                def levels(table, b=b, x=x):
                    return [
                        t
                        for t in range(1, 7)
                        if table[b - 2 * h][x] * 2**t <= n < table[b][x] * 2**t
                    ]

                for lo in levels(masks[0]):
                    for hi in levels(masks[1]):
                        crossings[x, lo, hi].append((w, b))
    for points in crossings.values():
        assert max(Counter(w for w, b in points).values()) <= 3
        for (w, b), (u, a) in combinations(points, 2):
            if u == w:
                continue
            for g in groups:
                assert b - 2 * h - max(g) * (u - w) < a < b + 2 * h - min(g) * (u - w)
            assert k * (u - w) < 8 * h
            counts["crossing comparisons"] += 1
    counts["threshold pairs"] = len(crossings)


def main():
    counts = Counter()
    check_lifts(counts)
    check_walks(counts)
    check_crossings(counts)
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    main()
