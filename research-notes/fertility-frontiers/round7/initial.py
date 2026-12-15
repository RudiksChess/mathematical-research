"""Separate direct binary inversion on the initial range and the extremizers."""
from collections import Counter
from functools import lru_cache
from math import factorial


def counts(word):
    @lru_cache(None)
    def visit(i, j):
        if i == j:
            return 1, 1
        m = word[j - 1]
        u = word[i:j - 1]
        if any(x > m for x in u):
            return 0, 0
        h, t = 0, 0
        for r in range(i, j):
            hl, tl = visit(i, r)
            hr, tr = visit(r, j-1)
            if m not in word[i:r]:
                h += hl * hr
            if m not in word[r:j-1]:
                t += tl * tr
        return h, t
    result = visit(0, len(word))
    visit.cache_clear()
    return result


def arrangements(bag, size):
    if not size:
        yield ()
    for i, n in enumerate(bag):
        if n:
            bag[i] -= 1
            for tail in arrangements(bag, size-1):
                yield (i+1,) + tail
            bag[i] += 1


def check_initial(k):
    limit = 12 // k
    expected = {1, 2**(k-1), 3*2**(k-2)}
    seen = set()
    total = 0
    for d in range(limit):
        tested = 0
        for prefix in arrangements([k]*d, k*d):
            w = prefix + (d+1,)*k
            h, t = counts(w)
            if 0 < h < 2**k and t > 0:
                assert h in expected and t == 1, (w, h, t)
                seen.add(h)
            tested += 1
        assert tested == factorial(k*d) // factorial(k)**d
        total += tested
    print(k, total, ','.join(map(str, sorted(seen))), sep='\t')


def boundary(k):
    for w, h in (((2, 1)*k + (3,)*k, 2**(k-1)),
                 ((3, 1, 1, 3) + (1, 3)*(k-2) + (2,)*k + (4,)*k, 3*2**(k-2))):
        assert set(Counter(w).values()) == {k}
        assert counts(w) == (h, 1), (w, h)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    print('k', 'targets', 'positive_H_with_positive_T_below_limit', sep='\t')
    for k in range(2, 13):
        check_initial(k)
    for k in range(2, 31):
        boundary(k)
    print('58 extremal examples passed')
