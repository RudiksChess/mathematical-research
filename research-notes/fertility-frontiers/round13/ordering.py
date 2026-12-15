"""Rational certificates for ordering.md and sign.md."""

from fractions import Fraction as Q
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O")


def bound(Y, U, E, j, i):
    y, Y1 = Y
    u, U1 = U
    e, E1 = E
    w = min(1 - j * u, U1 * (Y1 + 1 / Y1))
    if w < Q(5, 2) * u or E1 < (1 + u) / 2 + j * u * u:
        return True
    J = (w - u) * (w - 2 * u) / 2 + j * U1**2
    if e > (1 + U1) / 2 + J:
        return True
    J = min(J, E1 - (1 + u) / 2, Q(1, 2))
    T1 = (w - u) * (w - 2 * u) * (2 * w - 3 * u)
    v = min(E1 * (E1 - u), (1 - u * u) / 12 + J - J * J + T1 / 3)
    K = v / 2 + i * U1**2
    T = min(
        E1 * (E1 - u) * (2 * E1 - u),
        E1 * (E1 - u) * max(E1 - 2 * u, 0) / 2 + 3 * v * v / (2 * (e - U1)),
    )
    N = e + (1 + i) * u
    R = K + T / (3 * N)
    if 2 * K <= N * N and K:
        h = min(1 / N, T / (6 * K * K))
        R = K + T * h / 3 - K * K * h * h
    L = Q(10758, 100000) * y * N - N * N / 12 - 5 * U1**2 / 144
    return L > R


def cert(box, j, i, depth=0):
    if bound(*box, j, i):
        return 1
    if depth >= 60:
        raise Exception(box)
    idx = depth % 3
    a, b = box[idx]

    def sub(r):
        B = list(box)
        B[idx] = r
        return cert(B, j, i, depth + 1)

    return sub((a, (a + b) / 2)) + sub(((a + b) / 2, b))


for j in [0, 1]:
    for i in [0, 1]:
        print(j, i, cert([(Q(7, 2), Q(22)), (Q(0), Q(2, 5)), (Q(1, 2), Q(1))], j, i))


def lift(P, s=0, d=0):
    C = Counter()
    for a, c in P.items():
        for v in range(2, a + s + 1):
            C[v] += c
        C[a + s + 1 + d] += c
    return C


def moments(P):
    r = sum(P.values())
    g = Q(sum(i * c for i, c in P.items()), r)

    def m(n):
        return sum((i - g) ** n * c for i, c in P.items()) / r

    return g, m(2), m(3), m(4)


def mu(P):
    return Q(sum(i * c for i, c in P.items()), sum(P.values()))


def enum(P, steps):
    for s in range(2 if P.get(0) else 0, 135):
        U = lift(P, s)
        V = U
        for _ in range(steps - 1):
            V = lift(V)
        if mu(V) >= Q(7, 2):
            return
        for d in (0, 1):
            if not P.get(0) and ((s == 1 and d == 0) or s < d):
                continue
            if P.get(0) and s < 2 + d:
                continue
            W = lift(P, s, d)
            if steps == 1:
                if mu(W) < Q(7, 2):
                    yield W
            else:
                yield from enum(W, steps - 1)
    raise Exception


small = [P for h in range(1, 9) for P in enum({0: 1}, h)]
P = lift({0: 1}, 2)
for _ in range(8):
    P = lift(P)
assert mu(P) == Q(7, 2)
assert len(small) == 22
print("Nonempty prefixes with mean below 7/2:", len(small))


def ev(coeff, x):
    return sum(c * x**i for i, c in enumerate(coeff))


for j in range(9):
    L = Q(7, 4) + j
    M = Q(1, 2) - Q(9, 10) / (2 * L - 1)
    v = L * (L - 1) / 3
    t = L * (L - 1) * (L - 2) / 2 + 3 * v * v / (2 * (L - 1))
    f = M**4 / 12 + M * M / 12 + M * M * v / 2 + M * t / 3 - v * v / 4
    assert 75 * (2 * L - 1) ** 2 * (v * (1 - 2 * M / (L - 1)) - M * M) == ev(
        [Q(7637, 64), Q(685, 2), Q(1005, 2), 400, 100], j
    )
    assert -11250 * (2 * L - 1) ** 4 * f == ev(
        [
            Q(114085377, 8192),
            Q(19083715, 256),
            Q(19729275, 128),
            Q(2687125, 16),
            Q(2057675, 16),
            101125,
            71750,
            30000,
            5000,
        ],
        j,
    )
print("Both polynomial identities passed through their degree bounds")
