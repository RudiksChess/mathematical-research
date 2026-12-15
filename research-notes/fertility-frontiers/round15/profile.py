"""Two-parameter profile checks. Python 3.9+, no external dependencies."""

import importlib.util
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import count, product
from math import comb, factorial, prod
from pathlib import Path

source = Path(__file__).resolve().parents[1] / "round7" / "mixed.py"
spec = importlib.util.spec_from_file_location("r7mixed", source)
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)

D = 6
ONE = (1,) + (0,) * D


def binom(a, j):
    return prod(a - i for i in range(j)) // factorial(j)


def shift(Q, h, b):
    """Multiply by Z^h K^b in the ring truncated after degree D."""
    return tuple(
        sum(
            Q[i] * binom(b, r) * binom(h + r + u - 1, u)
            for i in range(d + 1)
            for r in range((d - i) // 2 + 1)
            for u in [d - i - 2 * r]
        )
        for d in range(len(Q))
    )


def times(Q, R):
    return tuple(sum(Q[i] * R[d - i] for i in range(d + 1)) for d in range(len(Q)))


def data(w):
    C = ref.score(w, {x: "HH" for x in w}, 0)
    v = 0
    while not C(v):
        v += 1
    Q = tuple(
        sum((-1) ** i * comb(len(w) + 1, i) * C(v + d - i) for i in range(d + 1))
        for d in range(D + 1)
    )
    return v, Q


def direct(w, k):
    m = max(w) + 1
    signs = {x: "HH" for x in w}
    signs[m] = "TH"
    return tuple(ref.score(w + [m] * k, signs, s)(0) for s in (0, 1))


def words(l):
    for width in range((l + 1) // 2, l + 1):
        for w in product(range(width), repeat=l):
            c = Counter(w)
            if len(c) == width and max(c.values()) <= 2:
                yield w, width


@cache
def stops():
    # For p <= 4 and v_U < c the length bound gives |U| <= 5.
    result = {}
    for l in range(1, 6):
        for U, y in words(l):
            v, _ = data(U)
            for c in (1, 2):
                if v < c:
                    V = U + (y,) * c
                    order, Q = data(V)
                    assert not order and 2 <= Q[0] and len(V) < 2 * Q[0]
                    if Q[0] <= 4:
                        result[Q] = V
    return result


@cache
def catalogue(n):
    assert 1 <= n <= 4
    if n == 1:
        return {ONE: ()}
    result = {}
    for Q, V in stops().items():
        if n % Q[0] == 0:
            for R, group in catalogue(n // Q[0]).items():
                result[times(Q, R)] = (V,) + group
    assert result
    return result


def inverse_checks():
    tested = covered = 0
    for l in range(1, 7):
        for w, width in words(l):
            v, Q = data(w)
            tested += 1
            n = Q[0]
            if v != 1 or n > 4:
                continue
            covered += 1
            assert any(
                shift(R, -j, j) == Q
                for R in catalogue(n)
                for j in range((l - 2) // 4 + 1)
            )
            vals = shift(Q, l + 1, 0)
            assert direct(list(w), 4) == (n, vals[3])
    print(
        "Lower words through length six",
        tested,
        "order one with leading count <=4",
        covered,
    )


def build(group, g, j, L):
    it = count(1)
    blocks = []
    for V in reversed(group):
        letters = [next(it) for _ in range(max(V) + 1)]
        blocks.append([letters[x] for x in V])
    A = blocks.pop() if blocks else [next(it)]
    while blocks:
        A = ref.join(A, blocks.pop(), next(it))
    if g == 1:
        X = [next(it)] + A
        for _ in range(j):
            v, u, y = next(it), next(it), next(it)
            X = [u, v] + X + [y, y]
        while len(X) < L:
            c = 2 if (L - len(X)) % 2 else 1
            X = [next(it)] * c + X + [next(it)]
        return X

    def complement(A):
        labels = sorted(x for x, c in Counter(A).items() if c == 1)
        B = [labels.pop(0)] if len(labels) % 2 else [0, 0]
        for x, y in zip(labels[::2], labels[1::2]):
            B = ref.join([x], B, y)
        assert A[-1] == B[-1] and len(B) > 1
        return B

    need = L - 4 * j - 2 * (j % 2)
    A = [next(it)] + A + [next(it)]
    B = complement(A)
    if (need - len(A + B)) % 4:
        A = [next(it)] * 2 + A + [next(it)]
        B = complement(A)
    while len(A + B) < need:
        A = [next(it)] + A + [next(it)]
        B = complement(A)
    for _ in range(j // 2):
        v, u, z, y = (next(it) for _ in range(4))
        A, B = [u, v] + A + [y, y], [u, v] + B + [z, z]
    if j % 2:
        v, u, y = (next(it) for _ in range(3))
        A = [u, u, v, v] + A + [y, y]
    return A + B


def constructions():
    tested = maximum = 0
    for n, g in product(range(1, 5), (1, 2)):
        for Q, group in catalogue(n).items():
            for j, excess in product(range(5), (0, g, 2 * g)):
                L = 4 * j + 4 * n + 16 + excess
                w = build(group, g, j, L)
                assert len(w) == L and all(g <= c <= 2 for c in Counter(w).values())
                vals = shift(Q, L - j + 1, j)
                for k in (2, 3, 4, 5, 7):
                    assert direct(w, k) == (n, vals[k - 1])
                    tested += 1
                maximum = max(maximum, L)
    print("Constructed joint counts", tested, "longest lower word", maximum)


def density(n, g):
    M = n * g
    total = Fraction(0)
    for r, s in product(range(2 * M), range(M)):
        intervals = []
        for Q in catalogue(n):
            c = Fraction(3, 2) + Fraction(Q[1], n)
            for h in range(int(c // 1) - 1, int(c // 1) + 3):
                a = r - h
                B = n * binom(a + 2, 2) + Q[1] * (a + 1) + Q[2]
                if (B - n * a) % M == s:
                    intervals.append((max(0, c - h), min(1, c - h + Fraction(1, 3))))
        end = 0
        for u, v in sorted(intervals):
            total += max(0, v - max(end, u))
            end = max(end, v)
    return total / (2 * M * M)


def equivalent(Q, R, g):
    n = Q[0]
    h, rem = divmod(Q[1] - R[1], n)
    if rem:
        return False
    b, rem = divmod(Q[2] - shift(R, h, 0)[2], n)
    return not rem and (h + b) % g == 0 and shift(R, h, b) == Q


def classes():
    for n, g in product(range(1, 5), (1, 2)):
        rho = density(n, g)
        assert Fraction(1, 3 * g * n) <= rho <= 1
        representatives = []
        for Q in catalogue(n):
            if not any(equivalent(Q, R, g) for R in representatives):
                representatives.append(Q)
            for h, b in product(range(-2, 3), repeat=2):
                assert equivalent(shift(Q, h, b), Q, g) == ((h + b) % g == 0)
        residues = sorted({Q[1] % n for Q in catalogue(n)})
        print(
            "n",
            n,
            "g",
            g,
            "k=2 residues",
            residues,
            "k=3 density",
            rho,
            "k=7 classes",
            len(representatives),
        )


def neutral(c):
    # K_c = 1 + sum_{i=1}^{c-1} t^{i+1} Z^i.
    return tuple(
        int(r == 0) + sum(comb(r - 2, i - 1) for i in range(1, min(c, r)))
        for r in range(D + 1)
    )


def uniform(M, n, b0, b):
    it = count(1)
    A = ref.tight(n - 1, it) + [next(it)] if n > 1 else [next(it)]
    v, Q = data(A)
    assert (v, Q[0]) == (0, n)
    cost = M - 1
    for c, frequency in enumerate(b, 2):
        for _ in range(frequency):
            A = [next(it) for _ in range(c)][::-1] + A + [next(it)] * c
            Q = times(Q, neutral(c))
            cost += c - 1
    leaves = [[x] * (M - f) for x, f in Counter(A).items() if f < M]
    leaves += [[next(it)] * M for _ in range(b0)]
    U1, U2, U3 = ([next(it)] * M for _ in range(3))
    L = [next(it)] * M
    roots = []
    for V in [A] + leaves:
        roots.append(next(it))
        L = ref.join(L, V, roots[-1])
    h2, h1, p, w = (next(it) for _ in range(4))
    q = [h1, h2] + roots[::-1]
    R = ref.join(U3, U2, q[-1])
    R = ref.join(R, U1, q[-2])
    for i in reversed(range(len(roots))):
        R = ref.join(R, [q[i + 2]] * (M - 2), q[i])
    P = ref.join([h1] * (M - 1), [h2] * (M - 1), p)
    V = [-i for i in range(1, M - 1) for _ in range(M)]
    X = [p] * (M - 1) + P + R + L + V + [w] * M
    assert set(Counter(X).values()) == {M}
    a = len(X) - cost
    return X, a, shift(times(Q, neutral(M)), a + 1, 0)


def general_checks():
    tested = maximum = 0
    for M, n in product((3, 4, 5), (1, 2, 4)):
        for b in product((0, 1), repeat=M - 1):
            for b0 in (0, 1):
                X, a, coeff = uniform(M, n, b0, b)
                if b0 == 0:
                    first = a
                else:
                    assert a == first + 2 * M
                for k in (M, 7):
                    assert direct(X, k) == (n, coeff[k - 1])
                    tested += 1
                maximum = max(maximum, len(X))
    print("Higher multiplicity joint counts", tested, "longest lower word", maximum)


if __name__ == "__main__":
    inverse_checks()
    constructions()
    classes()
    general_checks()
