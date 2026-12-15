"""Exact first-row densities by the formal substitutions in Round 16."""

import importlib.util
from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, floor, gcd, lcm
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "affine16", Path(__file__).resolve().parents[1] / "round16" / "profile.py"
)
affine16 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(affine16)


def add(x, y, h=1):
    return tuple(a + h * b for a, b in zip(x, y))


def scale(h, x):
    return tuple(h * t for t in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def eye(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def vertices(d):
    # Coordinates x1=1, x2 through xd. Active-set labels name facets.
    return {
        tuple([1] + [F(1, j + 2)] * j + [0] * (d - j - 1)): frozenset(range(d)) - {j}
        for j in range(d)
    }


def clip(P, row, label):
    val = {v: dot(v, row) for v in P}
    if max(val.values()) <= 0:
        return {}
    if min(val.values()) >= 0:
        return P
    new = {}
    for v in P:
        if val[v] < 0:
            continue
        if val[v] == 0:
            new[v] = P[v] | {label}
            continue
        new[v] = P[v]
        for w in P:
            if val[w] >= 0:
                continue
            shared = P[v] & P[w]
            if any(shared <= P[u] for u in P if u != v and u != w):
                continue
            q = F(val[v], val[v] - val[w])
            pt = add(v, add(w, v, -1), q)
            assert dot(pt, row) == 0
            new[pt] = shared | {label}
    return new


def det(mat):
    rows = [list(v) for v in mat]
    out = 1
    for i in range(len(mat)):
        j = next((j for j in range(i, len(mat)) if rows[j][i]), None)
        if j is None:
            return 0
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            out = -out
        out *= rows[i][i]
        for j in range(i + 1, len(mat)):
            if rows[j][i]:
                rows[j] = add(rows[j], rows[i], -F(rows[j][i], rows[i][i]))
    return out


def triangles(P, vertices):
    if len(vertices) == 1:
        yield tuple(vertices)
        return
    v = min(vertices)
    faces = {
        frozenset(x for x in vertices if lbl in P[x])
        for lbl in set().union(*(P[x] for x in vertices)) - P[v]
    }
    for face in faces:
        if not any(face < other for other in faces):
            for simplex in triangles(P, face):
                yield (v,) + simplex


def volume(P):
    return sum(abs(det(t)) for t in triangles(P, frozenset(P)))


def egcd(a, b):
    if not b:
        return abs(a), (1 if a >= 0 else -1), 0
    g, s, t = egcd(b, a % b)
    return g, t, s - (a // b) * t


def lattice(base, columns, row, N, residue):
    # Intersect x=base+columns*z with N*row*columns*z = residue mod N.
    if N == 1:
        return base, columns
    C = list(columns)
    values = [int(N * dot(c, row)) % N for c in C]
    a = values[0]
    for j, b in enumerate(values[1:], 1):
        if not b:
            continue
        h, p, q = egcd(a, b)
        C[0], C[j] = (
            add(scale(p, C[0]), C[j], q),
            add(scale(-b // h, C[0]), C[j], a // h),
        )
        a = h
    assert gcd(a, N) == 1
    base = add(base, C[0], residue * pow(a, -1, N) % N)
    C[0] = scale(N, C[0])
    assert all(dot(c, row) % 1 == 0 for c in C)
    return base, tuple(C)


@cache
def rows(d, u):
    U = tuple(u) + (0,) * (len(affine16.ONE) - len(u))
    coeff = affine16.affine(affine16.ONE, affine16.ONE, d, U)
    return tuple(zip(*coeff))


def domains(d, u, P, base, columns, index):
    # Last coordinate is automatically integral by equality of the output.
    r = len(u)
    if r == d:
        yield u, P, base, columns, index
        return
    matrix = rows(d, u)
    c, *row = matrix[r - 1]
    z = c + dot(base, row)
    N = lcm(*(F(dot(col, row)).denominator for col in columns))
    L = matrix[r][1:]
    low = -max(dot(v, L) for v in P)
    if r == 1:
        upper = [scale(F(1, 3), matrix[0][1:])]
    else:
        slack = add(matrix[0][1:], matrix[1][1:], -3)
        for i in range(2, r):
            slack = add(slack, matrix[i][1:], -1)
        upper = [matrix[r - 1][1:], slack]
    high = min(max(dot(v, add(b, L, -1)) for v in P) for b in upper)
    # low < u_(r+1) < high and z-(d-r)*u_(r+1) in Z/N.
    lo, hi = floor(N * ((d - r) * low - z)) + 1, ceil(N * ((d - r) * high - z))
    for j in range(lo, hi):
        if r == 1 and j != -1:  # order the pair by its first coordinate
            continue
        v = F(z + F(j, N), d - r)
        shifted = add(L, matrix[0][1:], v)
        P1 = clip(P, shifted, (r, 0))
        for i, b in enumerate(upper, 1):
            if P1:
                P1 = clip(P1, add(b, shifted, -1), (r, i))
        if not P1:
            continue
        b1, C1 = lattice(base, columns, row, N, j)
        v1 = u + (v,)
        actual = rows(d, v1)
        assert actual[r][1:] == shifted
        assert (actual[r - 1][0] + dot(actual[r - 1][1:], b1)) % 1 == 0
        yield from domains(d, v1, P1, b1, C1, index * N)


def evaluate(d):
    P = vertices(d)
    initial = volume(P)
    assert initial == F(2, factorial(d + 1))
    correction = 0
    seen = 0
    for u, poly, base, columns, index in domains(d, (1,), P, (0,) * d, eye(d), 1):
        assert abs(det(columns)) == index
        mat = rows(d, u)
        assert all((R[0] + dot(base, R[1:])) % 1 == 0 for R in mat)
        assert all(dot(c, R[1:]) % 1 == 0 for R in mat for c in columns)
        loss = volume(poly) / index
        assert loss > 0
        correction += loss
        seen += 1
        if d == 6:
            print("k 7 first overlap, coefficients", *(str(v) for v in u[1:]))
            print("index", index, "density loss at least", loss)
            return
    assert d <= 5 and seen == {4: 0, 5: 26}[d]
    print(
        "k",
        d + 1,
        "domains",
        seen,
        "upper",
        initial,
        "loss",
        correction,
        "density",
        initial - correction,
    )
    if d == 5:
        gap = correction / initial
        assert F(1, 1000000) < gap < F(11, 10000000)
        print("k 6 relative loss between 1/1000000 and 11/10000000")


if __name__ == "__main__":
    # The finite branching bounds in mixed.md, checked by rational powers.
    assert 4**2 * F(5, 8) ** 99 < 1
    for d in range(4, 7):
        evaluate(d)
