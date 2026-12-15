"""Exact checks for profile.md. Python 3.9+, standard library."""

import importlib.util
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import count, product
from math import factorial
from pathlib import Path

source = Path(__file__).resolve().parents[1] / "round15" / "profile.py"
spec = importlib.util.spec_from_file_location("profile15", source)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
ref = old.ref
D = 6
ONE = (1,) + (0,) * D
Z = (1,) * (D + 1)


def add(A, B, scale=1):
    return tuple(a + b * scale for a, b in zip(A, B))


def mul(A, B):
    return tuple(sum(A[j] * B[i - j] for j in range(i + 1)) for i in range(D + 1))


def inv(A):
    out = [F(1, A[0])]
    for i in range(1, D + 1):
        out.append(-out[0] * sum(out[i - j] * A[j] for j in range(1, i + 1)))
    return tuple(out)


def logp(A):
    assert A[0] == 1
    derivative = tuple(i * a for i, a in enumerate(A) if i) + (0,)
    V = mul(derivative, inv(A))
    return (0,) + tuple(F(V[i - 1], i) for i in range(1, D + 1))


def expp(A):
    assert not A[0]
    result = [1]
    for i in range(1, D + 1):
        result.append(F(sum(j * A[j] * result[i - j] for j in range(1, i + 1)), i))
    return tuple(result)


def compose(A, phi):
    out = (0,) * (D + 1)
    for a in reversed(A):
        out = add(mul(out, phi), ONE, a)
    return out


basis = [None, logp(Z)] + [
    add(logp(old.neutral(r)), logp(old.neutral(r - 1)), -1) for r in range(2, D + 1)
]


def decompose(A, d):
    out = []
    for r in range(1, d + 1):
        out.append(A[r])
        A = add(A, basis[r], -A[r])
    assert not any(A[: d + 1])
    return tuple(out)


@cache
def affine(Q, R, d, u):
    # u is phi(s)/s, represented by coefficients through degree D.
    phi = (0,) + u[:-1]
    V = mul(compose(mul(Z, Q), phi), inv(mul(Z, R)))
    c = add(logp(V), logp(tuple((i + 1) * a for i, a in enumerate(u))))
    c = add(c, logp(u), -d - 1)
    return [decompose(c, d)] + [decompose(compose(G, phi), d) for G in basis[1 : d + 1]]


def apply(cols, x):
    out = cols[0]
    for col, xi in zip(cols[1:], x):
        out = add(out, col, xi)
    return out


def value(Q, x):
    A = (0,) * (D + 1)
    for j, xi in enumerate(x, 1):
        A = add(A, basis[j], xi)
    return mul(mul(Z, Q), expp(A))[len(x)]


def substitution_checks():
    seen = 0
    for d, n in product(range(1, D + 1), range(1, 5)):
        catalogue = list(old.catalogue(n))
        Q, R = catalogue[0], catalogue[-1]
        for i in range(4):
            u = (1,) + tuple(
                F((-1) ** (i + r) * (r + i), r + 1) for r in range(1, D + 1)
            )
            x = tuple(9 * i + 2 * r for r in range(d))
            w = apply(affine(Q, R, d, u), x)
            assert value(Q, x) == value(R, w)
            for r in range(1, d + 1):
                v = list(u)
                v[r] += 1
                w2 = apply(affine(Q, R, d, tuple(v)), x)
                assert w2[: r - 1] == w[: r - 1] and w2[r - 1] - w[r - 1] == r - d
            seen += 1
    print("Rational substitutions", seen)


def points(a, d):
    def grow(left, x):
        if len(x) == d:
            yield x
            return
        cost = 3 if len(x) == 1 else 1
        for j in range(1 + min(x[-1], left // cost)):
            yield from grow(left - cost * j, x + (j,))

    yield from grow(a, (a,))


def collision_checks():
    seen = hits = 0
    for d in (2, 3, 4, 5):
        Qs = list(old.catalogue(4))
        prior = {}
        for a in range(2, 19):
            for x in points(a, d):
                for R in Qs:
                    y = value(R, x)
                    seen += 1
                    if y in prior:
                        Q, origin = prior[y]
                        u = list(ONE)
                        for r in range(1, d):
                            w = apply(affine(Q, R, d, tuple(u)), origin)
                            u[r] = F(x[r - 1] - w[r - 1], r - d)
                        assert apply(affine(Q, R, d, tuple(u)), origin) == x
                        hits += 1
                    prior[y] = (R, x)
    print("Cone points", seen, "collisions reconstructed", hits)


def group(M, c, b):
    # Enumerate labels in increasing order and make simultaneous chains.
    p, r = divmod(M, c)
    fresh = count()
    cols = {
        (branch, slot): [next(fresh) for _ in range((b + M - 1) // M)]
        for branch in range(p)
        for slot in reversed(range(c))
    }
    roots = {i: next(fresh) for i in range(-r, 1)}
    W = [[next(fresh)] * M for _ in range(p)]
    for i in range(1, b + 1):
        roots[i] = next(fresh)
        for j in range(p):
            leaves = [
                roots[i - 2 - v] if j == 0 and v < r else cols[j, v][(i - 1) // M]
                for v in range(c)
            ]
            assert W[j][-1] > max(leaves) and leaves == sorted(
                set(leaves), reverse=True
            )
            W[j] += leaves + [roots[i]] * c
    A = W[0]
    for B in W[1:]:
        assert A[-1] >= max(B) and B[0] < B[-1]
        A += B + [next(fresh)]
    counts = Counter(A)
    assert max(counts.values()) <= M
    assert sum(v < M for v in counts.values()) <= p * c + 2 * r + 2 + p
    return A, fresh, p * b


def complete(A, M, fresh, extra):
    leaves = [[x] * (M - v) for x, v in Counter(A).items() if v < M]
    if extra:
        w = next(fresh)
        leaves += [[w], [w] * (M - 1)]
    U1, U2, U3 = ([next(fresh)] * M for _ in range(3))
    L = [next(fresh)] * M
    roots = []
    for V in [A] + leaves:
        roots.append(next(fresh))
        L = ref.join(L, V, roots[-1])
    h2, h1, p, w = (next(fresh) for _ in range(4))
    q = [h1, h2] + roots[::-1]
    R = ref.join(U3, U2, q[-1])
    R = ref.join(R, U1, q[-2])
    for i in reversed(range(len(roots))):
        R = ref.join(R, [q[i + 2]] * (M - 2), q[i])
    P = ref.join([h1] * (M - 1), [h2] * (M - 1), p)
    V = [-i for i in range(1, M - 1) for _ in range(M)]
    X = [p] * (M - 1) + P + R + L + V + [w] * M
    assert set(Counter(X).values()) == {M}
    return X


def constructions():
    samples = built = 0
    for M in range(3, 11):
        for c in range(2, M + 1):
            for b in (1, M, 2 * M + 1, 6 * M):
                A, fresh, m = group(M, c, b)
                assert len(A) == 2 * c * m + (M // c) * (M + 1) - 1
                samples += 1
    for M, c in ((3, 2), (4, 2), (5, 3), (5, 2), (6, 4), (7, 3)):
        lengths = []
        for extra in (False, True):
            A, fresh, m = group(M, c, M + 1)
            X = complete(A, M, fresh, extra)
            lengths.append(len(X))
            x = (len(X) - (c - 1) * m - M + 1,) + tuple(
                1 + m * (r <= c) for r in range(2, M)
            )
            assert old.direct(X, M) == (1, value(ONE, x))
            built += 1
        assert lengths[1] == lengths[0] + 3 * M
    print(
        "Shared-root groups", samples, "uniform targets checked by inverse cuts", built
    )


if __name__ == "__main__":
    substitution_checks()
    collision_checks()
    constructions()
    print(
        "Uniform first-row densities for k=2..5",
        [str(F(2, factorial(k))) for k in range(2, 6)],
    )
