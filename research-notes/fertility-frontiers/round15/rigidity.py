"""Exact checks of rigidity.md and swaps.md. Standard library, Python 3.9+."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

if not __debug__:
    raise SystemExit("Enable assertions.")


def add(*terms):
    c = Counter()
    for term in terms:
        c.update(term)
    return {x: v for x, v in c.items() if v}


def shift(p, n, a=1):
    return {j + n: a * x for j, x in p.items()}


def sub(p, q):
    return add(p, shift(q, 0, -1))


def mul(p, q):
    return add(*(shift(p, j, x) for j, x in q.items()))


def power(p, n):
    ans = {0: 1}
    for _ in range(n):
        ans = mul(ans, p)
    return ans


def divide(p):
    """Divide a Laurent polynomial vanishing at one by z-1."""
    assert not sum(p.values())
    q = {}
    if not p:
        return q
    c = 0
    for i in range(min(p), max(p) + 1):
        c -= p.get(i, 0)
        if c:
            q[i] = c
    return q


def count(p):
    return sum(p.values())


def lift(p, s, e):
    c = Counter()
    for i, v in p.items():
        assert i + s >= 2 + e
        for j in range(2, i + s + 1):
            c[j] += v
        c[i + s + 1 + e] += v
    return dict(c)


def compressed(sequence):
    out = []
    for x in sequence:
        sign = 1 if x > 0 else -1
        if x and (not out or sign != out[-1]):
            out.append(sign)
    return out


def signs(p):
    return compressed(p[j] for j in sorted(p, reverse=True))


def subsequence(small, large):
    it = iter(large)
    return all(x in it for x in small)


def endpoint(p, letters):
    for s, e in letters:
        p = lift(p, s, e)
    return p


K = {-1: 1, 0: -1, 1: 1}
plus = {0: 1, 1: 1}
minus = {0: -1, 1: 1}
base = {2: 1, 3: 1}
prefixes = [base, lift(base, 2, 1), endpoint(base, [(1, 1)] * 3)]
rng = Random(41)


def mixed_row(p, modes, t):
    d, l = len(modes), sum(modes)
    shifts = [
        rng.randint(3, 8) if i == 0 and min(p) == 0 else rng.choice([e, 2, 3, 7])
        for i, e in enumerate(modes)
    ]
    q = sum(shifts) - t
    S = L = 0
    B = {}
    for h, (s, e) in enumerate(zip(shifts, modes), 1):
        S += s
        L += e
        f = shift(mul(power(plus, l), power(K, l - L)), q - S + 2 * d - 2 * h + 2)
        if h == 1:
            C = f
            assert max(C) - min(C) <= l + 2 * (d - 1)
            assert min(C.values()) > 0 and count(C) == 2**l
        else:
            term = mul(shift(f, 0, count(p)), power(minus, h - 2))
            assert max(term) - min(term) + 1 <= h - 1 + l + 2 * (d - h)
            B = add(B, term)
        p = lift(p, s, e)
    return q, C, B, shift(p, -t), tuple(zip(shifts, modes))


tested = 0
for d in range(1, 9):
    for l in range(d + 1):
        for _ in range(12):
            p = rng.choice(prefixes + [{0: 1}])
            modes = [1] * l + [0] * (d - l)
            rng.shuffle(modes)
            q, C, B, U, path = mixed_row(p, modes, rng.randint(-6, 6))
            rng.shuffle(modes)
            v, E, D, V, other = mixed_row(p, modes, rng.randint(-6, 6))
            g = mul(mul(power(minus, d - 1), power(plus, l)), sub(U, V))
            first = mul(
                mul(shift(p, 2 * d), power(mul(plus, K), l)),
                divide(sub({q: 1}, {v: 1})),
            )
            assert all(abs(t) <= count(p) * 2**l for t in first.values())
            assert g == add(first, shift(divide(sub(C, E)), 0, -count(p)), sub(D, B))
            assert len(signs(g)) <= 3 * d * d - d + 2 * d * l + 3
            assert g or path == other
            tested += 1
print("Mixed-mode expansions with fixed doubled count:", tested)


def differences(a, b):
    result = []
    j = 0
    for x, y in zip(a, b):
        j += x - y
        result.append(j)
    return result


tested = 0
for d in range(1, 9):
    for _ in range(250):
        p = rng.choice(prefixes)
        a = rng.choices([0, 2, 3, 7], k=d)
        b = rng.choices([0, 2, 3, 7], k=d)
        delta = differences(a, b)
        f = endpoint(p, zip(a, [0] * d))
        g = endpoint(p, zip(b, [0] * d))
        for h in (-3, 0, 2, delta[-1]):
            eta = delta[-1] - h
            allowed = compressed([eta] + [x - eta for x in delta])
            diff = sub(f, shift(g, h))
            assert diff or (a == b and h == 0)
            assert subsequence(signs(diff), allowed)
            tested += 1
print("Ordinary translated sign sequences:", tested)


def moments(p):
    return count(p), sum(i * x for i, x in p.items())


tested = jumps = ties = 0
for d in (3, 4, 5):
    for modes in product((0, 1), repeat=d):
        paths = defaultdict(list)
        p = prefixes[d - 3]
        for s in product((2, 3, 5), repeat=d):
            paths[sum(s)].append((s, moments(endpoint(p, zip(s, modes)))))
        for rows in paths.values():
            for (a, (h, da)), (b, (k, db)) in combinations(rows, 2):
                delta = differences(a, b)
                signs_here = compressed(delta)
                if len(signs_here) > 2:
                    continue
                tested += 1
                jumps += int(any(x * y < 0 for x, y in zip(delta, delta[1:])))
                if len(signs_here) == 1:
                    assert (h - k) * signs_here[0] > 0
                if h == k:
                    ties += 1
                    assert da != db
print("Mixed comparisons with at most one sign change:", tested)
print("Of these, strict jumps over zero:", jumps)
assert ties == 0
for modes, a, b, expected in [
    ((0, 0, 0), (15, 9, 26), (9, 26, 15), (25472, 534082, 499614)),
    ((0, 1, 0), (2, 1, 10), (0, 7, 6), (614, 5381, 4993)),
    ((1, 1, 1), (2, 1, 13), (1, 3, 12), (786, 8184, 8066)),
]:
    h, da = moments(endpoint(base, zip(a, modes)))
    k, db = moments(endpoint(base, zip(b, modes)))
    assert compressed(differences(a, b)) == [1, -1]
    assert (h, da, db) == expected and h == k and da > db
    print("Tied counts (modes, H, D1, D2):", modes, h, da, db)


def uterms(p, n):
    return [sum(c * comb(j - 2 + i, i) for j, c in p.items()) for i in range(n)]


def ratios(f):
    return [Q(y, x) for x, y in zip(f, f[1:])]


def dist(f, g):
    return max(abs(x - y) for x, y in zip(ratios(f), ratios(g)))


def ztimes(f):
    s = 0
    out = []
    for x in f:
        s += x
        out.append(s)
    return out


def random_initial():
    return endpoint(base, [(rng.randint(2, 7), rng.randint(0, 1)) for _ in range(7)])


tested = 0
for _ in range(60):
    f, g = (uterms(random_initial(), 15) for _ in range(2))
    for _ in range(6):
        s = rng.choice([0, 2, 4, 30])
        for _ in range(s + 1):
            h = dist(f, g)
            f, g = ztimes(f), ztimes(g)
            assert dist(f, g) <= h
            tested += 1
        f, g = f[1:], g[1:]
print("Nonexpansive convolutions by z:", tested)
