"""Short hare witnesses. Python 3.9+, standard library only."""
from collections import Counter
from functools import lru_cache
from math import isqrt
import argparse


def params(f):
    """Return q, s, b or None if the ordinary tower is used."""
    N = isqrt(f - 1) + 2
    t = isqrt(N*N - f)
    t += 1 + (N-t) % 2
    q = N - t
    s = t*t - (N*N - f)
    b = N + t - (q + 3)//2
    if q >= 3*s + 2 and b >= 2:
        return q, s, b
    # Optional shorter choices at small f.
    for q in reversed(range(3, 2*N, 2)):
        n, s = divmod(f, q)
        b = n - (q + 3)//2
        if q >= 3*s + 2 and b >= 2:
            return q, s, b
    return None


def wrap(w, b):
    """Multiply cut series by (1-t)^(-b) for b = 0 or b >= 2."""
    assert b == 0 or b >= 2
    for j in range(b//2):
        x = max(w) + 1
        w = (x,)*(1 + int(j == 0 and b % 2 == 1)) + w + (x+1,)
    return w


def seed(f):
    """Produce a word of hare fertility f with multiplicities <= 2."""
    if f < 0:
        raise ValueError('expected f >= 0')
    if f < 2:
        return (1,) if f else (2, 1)
    choice = params(f)
    if choice is None:
        w = wrap((1,)*(1+f%2), f - 2 - f%2)
        return w + (max(w)+1,)
    q, s, b = choice
    assert q*(q+3)//2 + q*b + s == f
    r = q - 3*s
    w = wrap((1,)*(1+r%2), r - 2 - r%2)
    for _ in range(s):
        x = max(w)+1
        w = (x+1, x) + w + (x+2, x+2)
    w = wrap(w + (max(w)+1,), b)
    return w + (max(w)+1,)


def uniformize(k, w):
    """Multiplicity completion from Rompich's first manuscript (hare)."""
    if k < 2:
        raise ValueError('expected k >= 2')
    def close(w, d):
        m = max(w) + 1 + d
        prefix = tuple(a for a in range(m-1, m-1-d, -1) for _ in range(k))
        return prefix + w + (m,)*k
    counts = Counter(w)
    w = close(w, k)
    for x, c in counts.items():
        if c < k:
            w = close(w + (x,)*(k-c), k-1)
    return w


def count(w):
    """Independent binary split recurrence at the first maximum."""
    @lru_cache(None)
    def rec(i, j):
        if i == j:
            return 1
        if max(w[i:j]) != w[j-1]:
            return 0
        return sum(rec(i,t)*rec(t,j-1) for t in range(i,w.index(w[j-1], i, j)+1))
    return rec(0,len(w))


def test():
    for f in range(1, 100001):
        p = params(f)
        if p:
            q,s,b = p
            assert q*(q+3)//2 + q*b + s == f
    print('100000 parameter checks (including fallback cases)')
    for f in [*range(301), 509, 991, 1999, 5003, 10007, 20011]:
        w = seed(f)
        assert max(Counter(w).values()) <= 2 and count(w) == f
        if f <= 35:
            for k in (2, 3):
                u = uniformize(k, w)
                assert set(Counter(u).values()) == {k} and count(u) == f
    print('307 seed and 72 uniform count checks passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('f', type=int, nargs='?')
    parser.add_argument('-k', type=int)
    parser.add_argument('--count', action='store_true', help='independent recurrence, small examples only')
    args = parser.parse_args()
    if args.f is None:
        test()
    else:
        w = seed(args.f)
        if args.k is not None:
            w = uniformize(args.k, w)
        print('Length', len(w))
        print('Target', *w)
        if args.count:
            print('Hare count', count(w))
