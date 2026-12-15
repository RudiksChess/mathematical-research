"""Check the two moment tests, decoding, and single-level CRT recovery."""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod


def pad(p, s, d):
    out = Counter()
    for j, a in p.items():
        if d:
            out[j+s-1] += a
            out[j+s+1] += a
            out[j+s] -= a
        else:
            out[j+s] += a
    return {j: a for j, a in out.items() if a}


def lift(f):
    out = Counter()
    for j, a in f.items():
        for i in range(2, j+2):
            out[i] += a
    return {j: a for j, a in out.items() if a}


def reverse(p):
    f = Counter({0: p[2]})
    for j, a in p.items():
        f[j-1] += a
        f[j-2] -= a
    return {j: a for j, a in f.items() if a}


def check():
    parents = [lift(pad({0: 1}, b, d)) for b in range(2, 9) for d in (0, 1) if b >= 2+d]
    modes = [(0, 0), (1, 1), (2, 0), (3, 1)]
    parents += [lift(pad(p, s, d)) for p in parents for s, d in modes]
    tests = 0
    for p, (s, d) in product(parents, modes):
        f = pad(p, s, d)
        out = lift(f)
        assert min(out.values()) > 0 and out[2] == out[3]
        assert reverse(out) == f
        lo = min(f)
        assert d == int(f.get(lo+1, 0) == 0) and s == lo-2+d
        a, b = sum(out.values()), sum(p.values())
        assert a == sum(j*w for j, w in f.items())
        for h, k in product(range(-2, 3), range(2, 8)):
            # Translate the signed measure by h. Clear the mean denominator.
            for anchor in (0, 1):
                def test(y):
                    return (b*y-a)**k * (y if anchor else b*y-a)

                signed = sum(w*test(j+h) for j, w in f.items()) - b*test(h)
                diff = sum(w*(test(j-1+h)-test(j-2+h)) for j, w in out.items())
                assert signed == diff
                tests += 1
    print("Signed polynomial tests", tests, "mode reversals", len(parents)*len(modes))


def markers():
    labels = [(p, v) for p in (23, 29, 31, 37, 41, 43) for v in range(1, 16, 2)]
    records = set()
    for group in combinations(labels, 3):
        factors = [p*v for p, v in group]
        if any(gcd(x, y) > 1 for x, y in combinations(factors, 2)):
            continue
        a = prod(factors)
        d = sum((a//b)*((b*b+6*b+1)//4) for b in factors)
        assert gcd(a, d) == 1
        for p, v in group:
            assert (a//p)*pow(4*d, -1, p) % p == v
        assert (a, d % a) not in records
        records.add((a, d % a))
    print("Recovered composite-label collections", len(records))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
    markers()
