"""Exact centered moments from explicit word histories, no random sampling."""

from collections import Counter
from math import isqrt

Y = 16384
prime = set(range(2, Y + 1))
for j in range(2, isqrt(Y) + 1):
    prime.difference_update(range(j * j, Y + 1, j))
pool = {p: set() for p in sorted(prime) if p > 10}
ordinary = {p: set() for p in pool}


def basic(k):
    return [0, 0] + [1] * k


def times(P, j):
    # Multiply by B_j using a rolling sum.
    out = [0, 0]
    c = 0
    for i in range(len(P) + j - 1):
        c += (P[i] if i < len(P) else 0) - (P[i - j] if i >= j else 0)
        out.append(c)
    return out


def lift(P, s, d):
    # z^h gives the list 2,...,h+1. In mode one move h+1 to h+2.
    out = [0] * (len(P) + s + 1 + d)
    c = 0
    for j in range(len(P) - 1, -s, -1):
        a = P[j] if j >= 0 else 0
        c += a
        out[j + s + 1] += c - d * a
        if d:
            out[j + s + 2] += a
    assert min(out) >= 0
    return out


def explore(P, side, plain):
    H = sum(P)
    D = sum(i * x for i, x in enumerate(P))
    if D > Y:
        return
    S = sum(i * i * x for i, x in enumerate(P))
    N = H * S - D * D
    for s in range((Y - D) // H + 1):
        a = D + s * H
        if s != 1 and a in pool and N % a:
            v = N * pow(2 * H, -1, a) % a
            pool[a].add(v)
            if plain:
                ordinary[a].add(v)
        if a * 2 > Y:
            continue
        for d in (0, 1):
            if (d == 0 and s == 1) or (d == 1 and s == 0):
                continue
            if a * a + 3 * H * a + N + 2 * d * H * H > 2 * H * Y:
                continue
            Q = lift(P, s, d)
            assert sum(Q) == a
            assert (
                2 * H * sum(i * x for i, x in enumerate(Q))
                == a * a + 3 * H * a + N + 2 * d * H * H
            )
            explore(Q, 2, plain and d == 0)
    for j in range(side, Y // D + 1):
        if 2 * j * D + j * (j + 3) * H > 2 * Y:
            break
        explore(times(P, j), j, False)


def energy(p, S, r):
    C = Counter({1: 1})
    den = 1
    for _ in range(r):
        new = Counter()
        for x, h in C.items():
            for y in S:
                new[x * y % p] += h
        C = new
        den *= len(S)
    assert sum(C.values()) == den
    return (p - 1) * sum(h * h for h in C.values()) - den**2, den**2


def packed(p, S):
    # Cyclic polynomial in a discrete logarithm, encoded in base 2^(8*w).
    g = 2
    while True:
        logs = {}
        a = 1
        while a not in logs:
            logs[a] = len(logs)
            a = a * g % p
        if len(logs) == p - 1:
            break
        g += 1
        assert g < p
    w = ((len(S) ** 6).bit_length() + 7) // 8
    shifts = [8 * w * logs[a] for a in S]
    length = (p - 1) * 8 * w
    mask = (1 << length) - 1
    code = 1
    output = []
    for r in range(1, 7):
        tmp = sum(code << s for s in shifts)
        code = (tmp & mask) + (tmp >> length)
        if r in (4, 6):
            raw = code.to_bytes(w * (p - 1), "little")
            counts = [
                int.from_bytes(raw[i : i + w], "little") for i in range(0, len(raw), w)
            ]
            den = len(S) ** r
            assert sum(counts) == den
            ans = ((p - 1) * sum(m * m for m in counts) - den**2, den**2)
            if p <= 257:
                assert ans == energy(p, S, r)
            output.append(ans)
    return output


for k in range(2, isqrt(2 * Y) + 1):
    explore(basic(k), 2, True)
    if k >= 3:
        explore(lift([1], k, 1), 2, False)
for p, S in pool.items():
    assert pow(4, -1, p) in ordinary[p] <= S
for bins in (ordinary, pool):
    print("ordinary path only" if bins is ordinary else "with sides and both modes")
    for y in [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]:
        samples = [(p, S) for p, S in bins.items() if y < p <= 2 * y]
        sizes = sorted(len(S) for p, S in samples)
        scores = [0, 0, 0, 0]
        for p, S in samples:
            for i, (num, den) in enumerate(packed(p, S)):
                r = 4 + 2 * i
                assert num >= 0
                scores[i] += num**65 * p ** (12 * r - 45) <= den**65
                scores[i + 2] += num**5 * p ** (r - 3) <= den**5
        print(
            y,
            len(samples),
            sum(sizes),
            sizes[0],
            sizes[len(sizes) // 2],
            sizes[-1],
            *scores,
        )

for q in (5, 7, 11, 17):
    for r in (4, 6):
        assert energy(q, range(1, q), r)[0] == 0
        assert energy(q, [1], r) == (q - 2, 1)
