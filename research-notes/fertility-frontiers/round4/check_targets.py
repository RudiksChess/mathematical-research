"""Generate both complete inverse sets and check them by forward simulation."""
from collections import Counter
from math import isqrt
from progression import count, forward, inverse
from targets import targets

print('prime', 'length', 'hare', 'tortoise', 'intersection', sep='\t')
for p,w in targets.items():
    assert set(Counter(w).values()) == {2}
    assert p >= 2 and all(p % d for d in range(2, isqrt(p)+1))
    fibers = []
    for hare in (True, False):
        xs = list(inverse(w, hare))
        assert len(xs) == len(set(xs)) == count(w, hare) == p
        assert all(forward(x, hare) == w for x in xs)
        fibers.append(set(xs))
    print(p, len(w), *map(len,fibers), len(set.intersection(*fibers)), sep='\t')
for word,hare in [('3321245',True),('332124',False),('4312345',True),('4312345',False)]:
    w = tuple(map(int,word))
    print(word, 'hare' if hare else 'tortoise',
          *(count(w[:i],hare)*count(w[i:],hare) for i in range(len(w)+1)), sep='\t')
