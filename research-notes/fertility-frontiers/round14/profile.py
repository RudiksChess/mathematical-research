"""Finite checks for profile.md by the Round 7 inverse-cut evaluator."""
from collections import Counter
from functools import cache
from itertools import count, permutations, product
from math import comb
from mixed import ref, words


def cut_data(w, size):
    T = ref.score(w, {x: "TT" for x in w}, 0)
    v = 0
    while T(v) == 0:
        v += 1
    assert T(v + 1) - T(v) >= len(w)
    Q = tuple(sum((-1)**j * comb(len(w) + 1, j) * T(v + i - j)
                  for j in range(i + 1)) for i in range(size))
    return v, Q


def times(A, B):
    return tuple(sum(A[j] * B[i-j] for j in range(i+1))
                 for i in range(len(A)))


def image(Q, L):
    d = len(Q) - 1
    return sum(c * comb(L + d - i, d - i) for i, c in enumerate(Q))


def solve(w, k):
    m = max(w, default=0) + 1
    signs = {x: "TT" for x in w}
    signs[m] = "TH"
    return tuple(ref.score(w + [m] * k, signs, side)(0) for side in (0, 1))


@cache
def primitives(K, k, limit):
    values = {}
    for l in range(1, limit):
        for U, width in words(l):
            if max(Counter(U).values()) > K:
                continue
            v, Q = cut_data(U, k)
            if v:
                continue
            V = U + (width,)
            v, Q = cut_data(V, k)
            assert not v and Q[0] >= len(V)
            if Q[0] <= limit:
                values[Q] = V
    return values


@cache
def catalogue(K, k, n, limit=6):
    if n == 1:
        return {(1,) + (0,) * (k-1): ()}
    options = {}
    for Q, V in primitives(K, k, limit).items():
        if n % Q[0] == 0:
            for R, vs in catalogue(K, k, n // Q[0], limit).items():
                options[times(Q, R)] = (V,) + vs
    assert options or K == 1
    return options


def realize(vs, K):
    fresh = count()
    blocks = []
    for V in reversed(vs):
        delta = [next(fresh) for _ in range(max(V) + 1)]
        blocks.append([delta[x] for x in V])
    A = blocks.pop() if blocks else [next(fresh)] * K
    while blocks:
        right = blocks.pop()
        assert A[-1] > max(right)
        A += right + [next(fresh)] * K
    B = [next(fresh)] * K
    for a, c in Counter(A).items():
        if c < K:
            B += [a] * (K-c) + [next(fresh)] * K
    w = B + A
    assert set(Counter(w).values()) == {K}
    return w


def extend(w, d):
    y = max(w) + 1
    return [y] * (d-1) + w + [y]


def exhaustive():
    seen = covered = 0
    for l in range(1, 6):
        for w, width in words(l):
            v, Q = cut_data(w, 5)
            K = max(2, max(Counter(w).values()))
            if Q[0] <= 6:
                assert Q in catalogue(K, 5, Q[0])
                covered += 1
            if v == 1:
                assert solve(list(w), 5) == (Q[0], image(Q, l))
            seen += 1
    print("TT words through length 5", seen, "with leading count <=6", covered)


def checks():
    seen = 0
    for K, k, n in product((2, 3, 4), (2, 3, 4, 5), range(1, 7)):
        for Q, vs in catalogue(K, k, n).items():
            w = realize(vs, K)
            assert len(w) <= 3 * n * K
            y = max(w) + 1
            for X in (w, extend(w, K), extend(w, 2), extend(w, 3), [y]*K + w + [y+1]):
                assert cut_data(X, k) == (1, Q)
                assert solve(X, k) == (n, image(Q, len(X)))
                seen += 1
    print("Catalogue realizations and extensions", seen)
    for n in range(1, 7):
        residues = sorted({(n + Q[1]) % (2 * n) for Q in catalogue(2, 2, n)})
        print("Uniform k=2, n =", n, "eventual residues modulo", 2*n, residues)


def rows():
    seen = 0
    for k in range(2, 7):
        assert solve([], k) == (1, 1)
        for n, w in ((1, [2]*k + [1]*k), (2, [1] + [2]*k + [1]*(k-1))):
            for r in range(2, 10):
                expected = n * comb(k*r+k-1, k-1) - (n-1) * comb(k*r+k-2, k-2)
                assert solve(w, k) == (n, expected)
                w = extend(w, k)
                seen += 1
    print("Small uniform row constructions", seen)


@cache
def graded(k, n):
    if n == 1:
        return {((1,) + (0,) * (k-1), 0): ()}
    options = {}
    for Q, V in primitives(1, k, 6).items():
        if n % Q[0] == 0:
            for (R, eta), vs in graded(k, n // Q[0]).items():
                options[times(Q, R), (eta + len(V) + 1) % 2] = (V,) + vs
    return options


def distinct():
    seen = covered = built = 0
    for l in range(1, 8):
        for w in permutations(range(l)):
            v, Q = cut_data(w, 4)
            if Q[0] <= 6:
                assert (Q, (l + 1 - v) % 2) in graded(4, Q[0])
                covered += 1
            seen += 1
    for k, n in product((2, 3, 4, 5), range(1, 7)):
        for (Q, eta), vs in graded(k, n).items():
            w = realize(vs, 1)
            assert len(w) <= 2*n and len(w) % 2 == eta
            for _ in range(3):
                assert len(set(w)) == len(w)
                assert cut_data(w, k) == (1, Q)
                assert solve(w, k) == (n, image(Q, len(w)))
                y = max(w) + 1
                w = [y] + w + [y+1]
                built += 1
    print("Permutations through length 7", seen, "with leading count <=6", covered,
          "graded constructions", built)


if __name__ == "__main__":
    exhaustive()
    checks()
    rows()
    distinct()
