"""Small independent checks for the review. Run with Python 3."""
from functools import lru_cache
from itertools import permutations, product
from math import comb

@lru_cache(None)
def count(w, hare):
    if not w:
        return 1
    m = max(w)
    if w[-1] != m:
        return 0
    # In the input the maximum that becomes the root is first for hare,
    # last for tortoise. Its forbidden side cannot contain another m.
    x = w[:-1]
    return sum(count(x[:i], hare)*count(x[i:], hare)
               for i in range(len(w)) if m not in (x[:i] if hare else x[i:]))

def data(s):
    w = tuple(map(int, s))
    d = sum(count(w[:i],True)*count(w[i:],True) for i in range(len(w)+1))
    return count(w,True), d, count(w,False)

def examples():
    for s, expected in {
        '3425156': (4,28,13), '43425156': (0,4,8), '643425156': (0,0,1),
        '12233': (19,62,7), '312233': (0,19,2), '122': (3,9,2),
        '643357128': (2,19,2), '33214455': (22,91,1), '212121333': (4,28,1)
    }.items():
        print(s, '(H,D_H,T)', data(s))
        assert data(s) == expected

def pop(w, weak):
    out = []
    start = 0
    for j in range(1,len(w)+1):
        if j == len(w) or w[j-1] < w[j] or (not weak and w[j-1] == w[j]):
            out.extend(reversed(w[start:j]))
            start = j
    return tuple(out)

def pops():
    for r in range(1,8):
        w = tuple(x for i in range(1,r+1) for x in (i,r+i,i,r+i))
        # All runs must end at descents in the output. Test both choices
        # for each ascending pair by applying the two actual forward maps.
        candidates = [tuple(x for j,b in enumerate(bits)
                            for x in w[2*j:2*j+2][::1-2*b])
                      for bits in product(range(2),repeat=2*r)]
        counts = [sum(pop(x,weak)==w for x in candidates) for weak in (True,False)]
        assert counts == [1, sum(comb(2*r+1-i,i) for i in range(r+1))]
        if r <= 2:
            all_words = set(permutations(w))
            assert counts == [sum(pop(x,weak)==w for x in all_words) for weak in (True,False)]
        print('pop',r,counts)

def words(n):
    if not n:
        yield ()
        return
    for w in words(n-1):
        d = max(w,default=0)
        for a in range(1,d+1):
            if w.count(a)<2:
                yield w+(a,)
        for a in range(1,d+2):
            yield tuple(x+(x>=a) for x in w)+(a,)

def balance(w):
    return sum((a<b)-(a>b) for a,b in zip(w,w[1:]))

def blocks(w, hare):
    i = 0
    while i < len(w):
        j = next(j for j in range(len(w),i,-1) if count(w[i:j],hare))
        yield i,j
        i = j

def spare(w, start=0):
    a = w.count(w[-1])
    if a == len(w):
        return
    children = list(blocks(w[:-a],True))
    if len(children)<=a:
        yield start,start+len(w)
    for i,j in children:
        yield from spare(w[i:j],start+i)

def lifts(w,start=0):
    if len(w)<2:
        return
    if w[-1] in w[:-1]:
        j = w.index(w[-1])+1
        yield from lifts(w[:j],start)
        yield from lifts(w[j:-1],start+j)
    elif count(w[:-1],False):
        yield start,start+len(w)
        yield from lifts(w[:-1],start)
    else:
        for i,j in blocks(w[:-1],False):
            yield from lifts(w[i:j],start+i)

def intervals_test():
    for n in range(1,9):
        nw = both = nodes = tight = 0
        for w in words(n):
            nw += 1
            if not count(w,True) or not count(w,False):
                continue
            both += 1
            intervals = list(lifts(w))
            assert len(intervals)==balance(w)
            for a,b in spare(w):
                nodes += 1
                slack = sum(a<=i and j<=b for i,j in intervals)-balance(w[a:b])+1
                assert slack>=0,(w,a,b)
                tight += slack==0
        print('C: length, words, both positive, spare nodes, equality',n,nw,both,nodes,tight)
        count.cache_clear()


if __name__ == "__main__":
    examples()
    pops()
    intervals_test()
