"""Independent finite checks of the tortoise cut series lemma."""
from functools import lru_cache
from math import comb


def words(n):
    if n == 0:
        yield ()
        return
    for w in words(n-1):
        for x in range(1, max(w, default=0)+2):
            if x in w:
                yield w+(x,)
            yield tuple(i+(i >= x) for i in w)+(x,)


@lru_cache(None)
def tortoise(w):
    if not w:
        return 1
    m = w[-1]
    if max(w) != m:
        return 0
    first_allowed = max((i+1 for i, x in enumerate(w[:-1]) if x == m), default=0)
    return sum(tortoise(w[:i])*tortoise(w[i:-1]) for i in range(first_allowed, len(w)))


@lru_cache(None)
def cuts(w, j):
    if not j:
        return tortoise(w)
    return sum(tortoise(w[:i])*cuts(w[i:], j-1) for i in range(len(w)+1))


if __name__ == '__main__':
    total = applicable = 0
    for n in range(1, 8):
        for w in words(n):
            total += 1
            v = next(j for j in range(n) if cuts(w, j))
            if cuts(w, v) == 1:
                applicable += 1
                for i in (1, 2):
                    assert cuts(w, v+i) == comb(n+i, n), w
    assert total == 52609
    print(f'Checked two coefficients for {applicable} applicable words among {total} targets.')
