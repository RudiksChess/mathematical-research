"""Finite diagnostics for the spare-depth argument. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round8"))
from checks import balance, blocks, count, lifts, words
from tree import weak, frontier

records = {}
forests = {}


@lru_cache(None)
def primes(x):
    out = []
    p = 2
    while p*p <= x:
        if not x % p:
            out.append(p)
            while not x % p:
                x //= p
        p += 1
    if x > 1:
        out.append(x)
    return out


def compress(w, start=0, above=0, unit=False):
    # Return the suppression data followed by tuples
    # (code, count, binary, spare count, j total, depth, left, right).
    a = w.count(w[-1])
    if a == len(w):
        return a, 0, []
    y = w[:-a]
    cuts = list(blocks(y, True))
    r = len(cuts)
    spare = r <= a
    width = exceptions = 0
    kids = []
    for i, j in cuts:
        m, n, child = compress(y[i:j], start+i, above+int(spare), unit)
        width += m
        exceptions += n
        kids.extend(child)
    if not spare:
        return width+1, exceptions+int(a == 2), kids
    b = count(w, True)
    d = weak(w, 1)
    code = (a, r, width, exceptions, tuple(sorted(v[0] for v in kids)))
    nodes = 1+sum(v[3] for v in kids)
    assert b >= max(2, 1+width)*prod(v[1] for v in kids)
    assert b >= 2**nodes
    if not kids:
        assert b == ((width+1)*(width+2)//2+exceptions if (a, r) == (2, 1)
                     else 1+width)
    if unit:
        c = Counter(p for v in kids for p in primes(v[1]))
        assert max(c.values(), default=0) <= 1+2*(above+1)
    key = (b, d, weak(w, 2))
    assert records.setdefault(code, key) == key
    return 0, 0, [(code, b, d, nodes, exceptions+sum(v[4] for v in kids),
                  1+max((v[5] for v in kids), default=0), start, start+len(w))]


def test(w, totals):
    h = count(w, True)
    if not h:
        return
    d = weak(w, 1)
    unit = gcd(h, d) == 1
    _, _, roots = compress(w, unit=unit)
    assert h == prod(v[1] for v in roots)
    assert (d-sum((h//v[1])*v[2] for v in roots)) % h == 0
    key = tuple(sorted(v[0] for v in roots))
    assert forests.setdefault(key, (h, d % h)) == (h, d % h)
    totals['positive hare words'] += 1
    if not count(w, False):
        return
    assert sum(v[3]-v[4] for v in roots) >= balance(w) >= 0
    if not unit:
        return
    totals['positive unit words'] += 1
    depth = max((v[5] for v in roots), default=0)
    intervals = list(lifts(w))
    if depth == 1:
        totals['depth one'] += 1
        for _, b, _, _, _, _, i, j in roots:
            inside = sum(i <= l and r <= j for l, r in intervals)
            if inside < balance(w[i:j]):
                assert b == 2
                totals['depth-one losses'] += 1
    for cut in range(len(w)+1):
        _, stops, _, groups = frontier(w, cut)
        c = Counter(p for i, j in stops for p in primes(count(w[i:j], True)))
        assert max(c.values(), default=0) <= 1+2*len(groups)
        assert sum(j-i > cut for i, j in intervals) <= len(stops)+len(groups)
        totals['stopping tests'] += 1


def tight(exp):
    if exp <= 3:
        return (1,)*(exp-1)
    a = tight(exp-2)
    x = max(a)+1
    return (x,)+a+(x+1,)


def join(v, w):
    a = tuple(x+max(w) for x in v)
    return a+w+(max(a)+1,)


def double(j):
    y = tight(j-1)
    m = max(y)+2
    return (m-1,)+y+(m,m)


def depth(w):
    return max((v[5] for v in compress(w)[2]), default=0)


def constructions():
    for j in range(3, 20, 2):
        w = double(j)
        assert count(w, True) == j and weak(w, 1) == j*(j+3)//2+1
        assert depth(w) == 1 and count(w, False) > 0
    w = join(double(3), double(5))
    for level in range(2, 6):
        w = join(w, tight(2))
        w += (max(w)+1,)
        a = count(w, True)
        d = weak(w, 1)
        f = count(w, False)
        b = count(w[:-1], False)
        assert depth(w) == level and b > 0
        for k in range(1, 4):
            w = (max(w),)+w+(max(w)+1,)
            assert depth(w) == level and count(w, True) == a
            assert weak(w, 1) == d+2*k*a and count(w, False) == f+2*k*b
    print("doubled seeds 9, successive promotions 4, wraps 12")


if __name__ == "__main__":
    totals = Counter()
    for n in range(1, 9):
        for w in words(n):
            test(w, totals)
        count.cache_clear()
        weak.cache_clear()
    print(*sorted(totals.items()), sep="\n")
    print("codes", len(records), "forests", len(forests))
    constructions()
