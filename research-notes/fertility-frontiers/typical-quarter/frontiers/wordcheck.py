"""Check the extended alphabet on words by independent inverse recursion."""
from pathlib import Path
import sys
from itertools import accumulate, combinations_with_replacement
from math import comb
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"next"))
from uniform_checks import above, fresh, count, cut, series

if not __debug__:
    raise SystemExit("Enable assertions")


def tight(j):
    w=(0,0) if j%2 else (0,)
    while len(w)+1 < j:
        w=fresh(w)+w+(max(w)+2,)
    assert len(w)+1==j
    return w


def word(parent, side, d, s):
    w=parent
    for i,j in enumerate(side):
        v=tight(j)
        v=v+fresh(v)
        w=above(w,v)
        if i < d-1:
            w=w+v[-1:]+v+fresh(w)*2
        else:
            w=w+v+fresh(w)
    if d:
        v=tight(s-d+2)
        w=above(w,v)
        return w+v+fresh(w)*2
    if s:
        v=tight(s)
        w=above(w,v)
        w=w+v+fresh(w)
    return w+fresh(w)


def polynomial(old,side,d,s):
    # Ordinary polynomials in z, stored from constant coefficient up.
    p=[0]*(s-d)+old
    for q in [[1,-1,1]]*d+[[0,0]+[1]*j for j in side]:
        a=[0]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q):
                a[i+j]+=x*y
        p=a
    return [0,0]+list(accumulate(p[:0:-1]))[::-1]


def check(w,g):
    assert max(Counter(w).values())<=2 and count(w,False)>0
    assert all(x>=0 for x in g) and g[2]*g[3]>0 and g[-1]==1
    # z^a = (1-u)^(-a)
    assert series(w,4)==tuple(sum(x*comb(a+j-1,j) for a,x in enumerate(g) if a)
                               for j in range(4))
    cut.cache_clear()
    count.cache_clear()


v=tight(4)
v+=fresh(v)
seed=v+fresh(v)
base=polynomial([0,0,1,1,1,1],(),0,0)

if __name__=='__main__':
    check(seed,base)
    seen=set()
    for n in range(4):
        for side in combinations_with_replacement([2,3,4,6],n):
            for d in range(n+2):
                if d and 2 in side and 3 in side:
                    continue
                for s in (d,d+2):
                    w=word(seed,side,d,s)
                    g=polynomial(base,side,d,s)
                    check(w,g)
                    assert tuple(g) not in seen
                    seen.add(tuple(g))
    print("Distinct one-step polynomials with four direct coefficients",len(seen))
    for d in range(1,13):
        side=[2]*min(8,d-1)+[4]*max(0,d-9)
        check(word(seed,side,d,d),polynomial(base,side,d,d))
    print("All twelve positive modes checked at minimum padding")
    w,g=seed,base
    for side,d,s in [([3,6],3,4),([2,3],0,0),([2,2,4],4,4),([],1,2)]:
        w,g=word(w,side,d,s),polynomial(g,side,d,s)
        check(w,g)
    print("Four successive steps, length",len(w),"H",sum(g),"T",count(w,False))
    assert polynomial(base,[2,3],1,1)==polynomial(base,[6],0,2)
    print("Removing the side exclusion produces the predicted collision")
