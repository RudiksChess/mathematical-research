"""Verify integer-order.md with output trees, direct stacks, and forest series.

Python 3.9+, no dependencies. Default runs through length 10 by common
outputs and length 7 by independent stack and forest checks. Profiles list
multiplicities starting at the greatest letter.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product


def compositions(n):
    if n == 0:
        yield ()
    for i in range(1, n + 1):
        for tail in compositions(n - i):
            yield (i,) + tail


def splits(profile):
    for left in product(*(range(k + 1) for k in profile)):
        yield tuple(x for x in left if x), tuple(k - x for k, x in zip(profile, left) if k != x)


def inputs(profile):
    if not any(profile):
        yield ()
    for i, k in enumerate(profile):
        if k:
            smaller = profile[:i] + (k-1,) + profile[i+1:]
            for word in inputs(smaller):
                yield (len(profile)-i,) + word


def sort_once(word, hare):
    out, stack = [], []
    for x in word:
        while stack and (stack[-1] < x or (stack[-1] == x and not hare)):
            out.append(stack.pop())
        stack.append(x)
    return tuple(out + stack[::-1])


def direct(profile):
    hist = Counter()
    for w in inputs(profile):
        h = sort_once(w, True)
        if h == sort_once(w, False):
            hist[h] += 1
    return hist


@lru_cache(None)
def roots(p):
    """Common counts by splitting at the first maximum, allowing absent ranks."""
    if not p:
        return {(): 1}
    if p[0] == 0:
        return roots(p[1:])
    tail = (len(p),) * p[0]
    hist = Counter()
    for left in product(*(range(k+1) for k in p[1:])):
        right = tuple(k-x for k, x in zip(p[1:], left))
        for a, h in roots(left).items():
            for b, t in roots(right).items():
                hist[a+b+tail] += h*t
    return dict(hist)


def add_product(dest, a, b, shift):
    for u, x in a.items():
        for v, y in b.items():
            dest[tuple(i+j+shift for i, j in zip(u,v))] += x*y


@lru_cache(None)
def transform(profile, q):
    """Apply T to the forest polynomial at a fixed profile."""
    poly = Counter()
    for u, x in forest(profile, q).items():
        for removed in product(*(range(min(2,i)+1) for i in u)):
            v = tuple(i-j for i,j in zip(u,removed))
            poly[v] += x * (2 ** removed.count(1))
    return dict(poly)


@lru_cache(None)
def p_series(profile, q):
    if not profile:
        return dict.fromkeys(product(range(2), repeat=q), 1)
    return {tuple(i+1 for i in u): x for u,x in transform(profile,q).items()}


@lru_cache(None)
def forest(profile, q):
    """Equation (1) at one content coefficient; zero counts are removed by rank."""
    if not profile:
        return {(0,)*q: 1}
    h = profile[0]
    poly = Counter()
    for left, right in splits(profile[1:]):
        if h == 1:
            add_product(poly,forest(left,q),transform(right,q),1)
        else:
            add_product(poly,forest((h-1,)+left,q),p_series(right,q),0)
    return dict(poly)


@lru_cache(None)
def moment(p,q):
    return sum(x**q for x in roots(p).values())


@lru_cache(None)
def trees(word, j):
    if j == 0:
        return int(not word)
    if len(word) < j:
        return 0
    if j == 1:
        if any(x != max(word) for x in word[-word.count(max(word)):]):
            return 0
        v = word[:-word.count(max(word))]
        return (trees(v,2) + 2*trees(v,1)) if v else 1
    return sum(trees(word[:i],1)*trees(word[i:],j-1) for i in range(1,len(word)))


def d(w):
    return trees(w,0) + 2*trees(w,1) + trees(w,2)


def scalar_top(p):
    b = p[1]
    hist = Counter()
    for w in inputs(p[2:]):
        for i in range(len(w)+1):
            u,v = w[:i],w[i:]
            if not u:
                e = trees(v,1)+2*trees(v,2)+trees(v,3)
                hist[e+(b+1)*d(v)] += 1
            else:
                hist[trees(u,1)*d(v)] += 1
                hist[d(u)*d(v)] += b-1
    hist.pop(0,None)
    return +hist


def check(n, extra):
    table = {}
    target_count = 0
    for p in compositions(n):
        if not extra and min(p) == max(p):
            continue
        v = roots(p)
        target_count += len(v)
        hist = Counter(v.values())
        table[p] = tuple(sum(f**q * m for f,m in hist.items()) for q in range(7))
        if extra:
            assert direct(p) == v, p
            if len(p) >= 2:
                assert scalar_top(p) == hist, p
            for q in (1,2,3):
                assert forest(p,q)[(1,)*q] == table[p][q], (p,q)
    comparisons = ties = 0
    attained = [0]*6
    for p, values in table.items():
        for i,(a,b) in enumerate(zip(p,p[1:])):
            if a >= b:
                continue
            other = table[p[:i]+(b,a)+p[i+2:]]
            comparisons += 1
            assert values[0] >= other[0]
            tie = values[0] == other[0]
            assert tie == (not p[i+2:] or (i == 1 and p[i:] == (1,2,1))), p
            ties += tie
            for q in range(1,7):
                h, tail = p[:i], p[i+2:]
                top = moment((a,b)+tail,q) - moment((b,a)+tail,q)
                assert top >= ((b+1)**q - (a+1)**q) * moment((1,)+tail,q)
                lower = moment(h+(1,),q)*top
                gap = values[q] - other[q]
                assert gap >= lower, (p,i,q,lower,gap)
                attained[q-1] += (gap == lower)
                if extra and q<=3:
                    base, swapped = forest(p,q), forest(p[:i]+(b,a)+p[i+2:],q)
                    assert all(base.get(u,0) >= x for u,x in swapped.items())
                    # The x-heavy side rises toward the center.
                    before = forest(p[:i]+(b+1,)+((a-1,) if a>1 else ())+p[i+2:],q)
                    assert all(swapped.get(u,0) >= x for u,x in before.items())
    print(n, len(table), target_count, comparisons, ties, *attained, sep='\t', flush=True)
    roots.cache_clear()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, default=10)
    parser.add_argument('--extra', type=int, default=7)
    args = parser.parse_args()
    print('N','profiles','support','compared','ties_q0',
          *('tight_q'+str(q) for q in range(1,7)),sep='\t')
    for size in range(1,args.limit+1):
        check(size,size<=args.extra)
