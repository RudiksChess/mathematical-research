"""Independent stack histograms for the first gap and the thirteen reduction."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from moments import arrangements, forward, inverse_count
from common_check import compositions, common


def balance(w):
    return sum((x < y) - (x > y) for x,y in zip(w,w[1:]))


def ratio(w,h):
    return Fraction(h) / Fraction(2)**balance(w)


def join(a,b):
    x = tuple(t + max(b) for t in a) + b
    return x + (max(x)+1,)


def classify(w):
    # Verify the entire structural decomposition using arbitrary binary cuts.
    if len(set(w)) <= 1:
        return 0
    ranks = {x:i+1 for i,x in enumerate(sorted(set(w)))}
    z = tuple(ranks[x] for x in w)
    if z in [(1,2),(1,1,2),(1,2,2),(1,2,3),(1,2,3,4)]:
        return int(z==(1,2,2))
    u = w[:-1]
    assert max(u) < w[-1] and inverse_count(u,True)==0
    cuts = [i for i in range(1,len(u)) if
            inverse_count(u[:i],True) and inverse_count(u[i:],True)]
    i, = cuts
    return classify(u[:i])+classify(u[i:])


def test():
    allowed = {Fraction(x,y) for x,y in [(1,1),(5,4),(3,2),(25,16),
                                         (7,4),(15,8),(125,64)]}
    observed = set()
    for n in range(1,8):
        total = good = 0
        for profile in compositions(n):
            h, c = Counter(), Counter()
            for w in arrangements(profile):
                total += 1
                y = forward(w,True)
                h[y] += 1
                if y == forward(w,False):
                    c[y] += 1
            for w,v in h.items():
                assert v >= 2**max(balance(w[:i]) for i in range(n+1))
                r = ratio(w,v)
                if r >= 2:
                    continue
                good += 1
                observed.add(r)
                bad = classify(w)
                assert bad in (0,1) and 3*c[w] == (3-bad)*v
                if r==1:
                    assert n >= 3*balance(w)-1
        print(n,total,good)
    pair, triple = (1,2), (1,2,3)
    for w in [join(triple, triple), join((1,2,2),triple),
              join(triple,join(triple,triple))]:
        observed.add(ratio(w,inverse_count(w,True)))
        assert 3*common(w) == (3-classify(w))*inverse_count(w,True)
    assert observed == allowed
    print('Ratios', *sorted(observed))
    w = pair
    for d in range(1,13):
        assert len(w)==3*d-1 and balance(w)==d and inverse_count(w,True)==2**d
        w = join(w,pair)
    print('Sharp examples through balance 12')


def independent_thirteen():
    # Inverse recurrence only, without using the forward tables of check_thirteen.
    core, root = Counter(), Counter()
    for p in compositions(6):
        if max(p)>2:
            continue
        for w in arrangements(p):
            h = inverse_count(w,True)
            b = sum(inverse_count(w[:i],True)*inverse_count(w[i:],True)
                    for i in range(1,6))
            if h==2 and b==9 and balance(w)==1:
                core[inverse_count(w,False)] += 1
            if p==(2,2,2) and h==0 and b==2 and balance(w)==0:
                root[inverse_count(w+(3,3),False)] += 1
    assert core=={2:67,4:5,6:10} and root=={2:2,7:2}
    print('Thirteen inverse checks',sorted(core.items()),sorted(root.items()))


if __name__ == '__main__':
    test()
    independent_thirteen()
