"""Exact Laurent checks for long.md. Requires only Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O.")


def add(*terms):
    result = Counter()
    for term in terms:
        result.update(term)
    return {j: v for j, v in result.items() if v}


def shift(poly, n, scale=1):
    return {j+n: v*scale for j, v in poly.items()}


def sub(left, right):
    return add(left, shift(right, 0, -1))


def mul(left, right):
    return add(*(shift(left, j, v) for j, v in right.items()))


def power(p, n):
    out = {0: 1}
    for _ in range(n):
        out = mul(out, p)
    return out


K = {-1: 1, 0: -1, 1: 1}
a = {-2: -1, -1: 1}


def lift(poly, s, mode):
    out = Counter()
    for j, v in poly.items():
        for k in range(2, j + s + 1):
            out[k] += v
        out[j + s + 1 + mode] += v
    assert min(out) == 2 and out[2] == sum(poly.values())
    padded = add({0: out[2]}, mul(a, out))
    assert min(padded) == s - mode + min(poly)
    assert padded == shift(mul(power(K, mode), poly), s)
    return out


def row(P, shifts, modes, q):
    d = len(modes)
    S = t = 0
    B = {}
    for h, (s, e) in enumerate(zip(shifts, modes)):
        S += s
        t += e
        term = mul(power(a, h), power(K, sum(modes) - t))
        assert len(term) <= 2*d-h-1
        B = add(B, shift(term, q-S, sum(P.values())))
        if not h:
            H = sum(j*v for j, v in P.items()) + s * sum(P.values())
        P = lift(P, s, e)
        if not h:
            assert H == sum(P.values())
    assert len(B) <= (3*d*d-d)//2
    aligned = shift(P, q-S)
    return q, B, aligned, shifts, H


def triple(P, modes, rows):
    d = len(modes)
    m = (3*d*d-d)//2
    ad = power(a, d)
    for q, B, aligned, *_ in rows:
        A = shift(power(K, sum(modes)), q)
        assert mul(ad, aligned) == sub(mul(A, P), B)

    def det(col):
        return add(*(shift(sub(rows[(i+1)%3][col], rows[(i+2)%3][col]), rows[i][0])
                     for i in range(3)))

    assert len(det(1)) <= 6*m
    assert not add(det(1), mul(ad, det(2)))


def degree(p, q):
    return max(p) - max(q)


def lead(p, q):
    return Fraction(p[max(p)], q[max(q)])


def degrees(P, modes, rows, cases):
    # Fit P*, U* to two arbitrary rows. No hypothesis on true jet equality.
    (q, B, *_), (v, D, *_) = rows
    A, F = (shift(power(K, sum(modes)), j) for j in (q, v))
    den = sub(A, F)
    num = sub(B, D)
    U = sub(mul(A, num), mul(B, den))
    if not (num and U):
        return
    p, u = degree(num, den), degree(U, den)
    for qi, Bi, aligned, ss, H in rows:
        Ai = shift(power(K, sum(modes)), qi)
        assert U == sub(mul(Ai, num), mul(Bi, den))
        e = modes[0]
        if u - qi - sum(modes) == p:
            cases["unique q"] += 1
            continue
        if u - qi - sum(modes) < p:
            assert -ss[0]-e == p
            cases["direct first shift"] += 1
            continue
        assert qi-ss[0] == u - sum(modes) + e
        first = shift(power(K, e), ss[0])
        Cden = mul(Ai, den)
        Cnum = add(shift(Cden, 0, sum(P.values())), mul(first, U))
        one = mul(mul(first, num), Ai)
        two = sub(one, Cnum)
        assert degree(two, Cden) == -1 - ss[1] - modes[1]
        assert lead(two, Cden) == H
        if Cnum and degree(Cnum, Cden) == ss[0] + e + p:
            cases["fixed C degree"] += 1
        elif max(two) > max(one):
            assert -lead(Cnum, Cden) == H
            cases["fixed C coefficient"] += 1
        else:
            assert lead(num, den) == H
            cases["second cancellation"] += 1


cases = Counter()
trials = 0
for d in range(1, 7):
    k = 9*d*d - 4*d - 1
    assert k+d+1 == 6*((3*d*d-d)//2)
    if d > 1:
        assert (4**d-1)//3 == 1 + 4*((4**(d-1)-1)//3)
    if d == 4:
        assert k == 127
    for modes in product((0, 1), repeat=d):
        for prefix in ({0: 1}, {2: 1, 3: 1}, lift({2: 1, 3: 1}, 3, 1)):
            rows = []
            for idx, q in enumerate((-3, 6, 9)):
                ss = [2 + ((h+1)*(idx+1) % 5) for h in range(d)]
                if min(prefix) == 0:
                    ss[0] += modes[0]
                else:
                    ss[-1] = modes[-1] if idx == 1 else ss[-1]
                rows.append(row(prefix, ss, modes, q))
            triple(prefix, modes, rows)
            trials += 1
print("Laurent and determinant checks on triples of paths:", trials)

for modes in product((0, 1), repeat=2):
    P = {2: 1, 3: 1}
    for s, b, t, c, q in product((2, 3, 6), (2, 4), (2, 3, 6), (2, 4), range(1, 10)):
        rows = (row(P, (s, b), modes, 0), row(P, (t, c), modes, q))
        degrees(P, modes, rows, cases)
assert len(cases) == 5
print("Degrees of the two-row rational functions at infinity:")
for key, n in sorted(cases.items()):
    print(" ", key, n)
print("Order sufficient for four against arbitrary length:", 127)
