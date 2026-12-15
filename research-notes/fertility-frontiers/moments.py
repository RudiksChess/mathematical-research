"""Check small instances by direct simulation and independent binary inverse counts.
Python 3.9+. Run python3 moments.py or python3 moments.py 2,1,2 3,3,3.
Each comma-separated profile lists multiplicities in increasing letter order.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, prod
from sys import argv


def arrangements(profile):
    counts = list(profile)
    def generate(prefix):
        if not any(counts):
            yield prefix
        for i, size in enumerate(counts):
            if size:
                counts[i] -= 1
                yield from generate(prefix+(i,))
                counts[i] += 1
    return generate(())


def forward(x, hare):
    stack, out = [], []
    for v in x:
        while stack and (stack[-1] < v or (not hare and stack[-1] == v)):
            out.append(stack.pop())
        stack.append(v)
    return tuple(out + stack[::-1])


@lru_cache(maxsize=100000)
def inverse_count(w, hare):
    if not w:
        return 1
    m, rest = w[-1], w[:-1]
    if max(w) > m:
        return 0
    return sum(inverse_count(rest[:i],hare)*inverse_count(rest[i:],hare)
               for i in range(len(w)) if m not in (rest[:i] if hare else rest[i:]))


def check(profile):
    if not profile or min(profile) < 1:
        raise ValueError('Use positive multiplicities')
    N = sum(profile)
    M = factorial(N)//prod(map(factorial, profile))
    h, t, c = Counter(), Counter(), Counter()
    for w in arrangements(profile):
        H, T = forward(w, True), forward(w, False)
        h[H] += 1
        t[T] += 1
        if H == T:
            c[H] += 1
            assert w[-(profile[-1]-1):] == (len(profile)-1,)*(profile[-1]-1) or profile[-1] == 1
    assert sum(h.values()) == sum(t.values()) == M
    if max(profile) == 1:
        assert h == t
    for w in arrangements(profile):
        assert h[w] == inverse_count(w, True)
        assert t[w] == inverse_count(w, False)
    both = h.keys() & t.keys()
    hh = sum(i*i for i in h.values())
    tt = sum(i*i for i in t.values())
    ht = sum(h[w]*t[w] for w in both)
    cc = sum(i*i for i in c.values())
    assert cc <= ht and ht*ht <= hh*tt
    assert 1 <= sum(c.values()) <= M
    if len(profile)==2:
        assert hh == M*M
    print(','.join(map(str,profile)), M, len(h), len(t), len(both),
          Fraction(hh,M), Fraction(tt,M), Fraction(ht,M), Fraction(sum(c.values()),M), Fraction(cc,M), sep='\t')


if __name__ == '__main__':
    profiles = [tuple(map(int,s.split(','))) for s in argv[1:]] or [
        (1,)*5, (2,)*2, (2,)*3, (2,)*4, (2,)*5, (3,)*2, (3,)*3, (1,2,1,3), (3,1,2,1)]
    print('profile','size','support_H','support_T','common_support','HH','TT','HT','Pr_agree','CC',sep='\t')
    for profile in profiles:
        check(profile)
