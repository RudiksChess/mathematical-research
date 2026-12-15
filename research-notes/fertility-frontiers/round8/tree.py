"""Compare the five local identities with direct weak cuts on normalized words."""
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from checks import count, blocks, words, balance

J=6


@lru_cache(None)
def weak(w,j):
    if j==0:
        return count(w,True)
    return sum(count(w[:i],True)*weak(w[i:],j-1) for i in range(len(w)+1))


def series(w):
    c=[weak(w,j) for j in range(J+3)]
    return [c[0]]+[b-a for a,b in zip(c,c[1:])]


def mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]


def valuation(c,q):
    best=J+1
    for i,a in enumerate(c[:J+1]):
        if not a:
            continue
        while a%q==0:
            i+=1
            a//=q
        best=min(best,i)
    return best


def audit(w):
    a=w.count(w[-1])
    v=series(w)
    num=den=1
    for j,x in enumerate(v):
        assert x*den>=num,(w,j,x,num,den)
        num*=len(w)+1+2*j
        den*=2*(j+1)
    if a==len(w):
        return 'leaf'
    y=w[:-a]
    children=[y[i:j] for i,j in blocks(y,True)]
    r=len(children)
    delta=a+1-r
    kind=str(a)+str(r)
    assert delta>=0 and balance(w)==sum(map(balance,children))+2-r
    prod=[1]+[0]*(J+2)
    parts=[series(ch) for ch in children]
    for f in parts:
        prod=mul(prod,f)
    first=list(accumulate(prod))
    second=list(accumulate(first))
    if kind=='12':
        rhs=first
    elif kind=='23':
        rhs=[x+y for x,y in zip(prod,[0]+second)]
    elif kind=='11':
        rhs=first[1:]
    elif kind=='21':
        rhs=[x+y for x,y in zip(first[2:],[0]+list(accumulate(first[1:])))]
    elif kind=='22':
        rhs=[x+y for x,y in zip(first[1:],[0]+second)]
    else:
        raise AssertionError(kind)
    assert v[:J+1]==rhs[:J+1],(w,v,rhs)
    for ch in children:
        assert all(weak(w,j)>=weak(ch,j+delta) for j in range(J+1))
    for q in (2,3,5,7,11,13,17,19):
        # Truncation at J+1 only weakens the right side.
        assert valuation(v,q)>=min(J+1,sum(valuation(f,q) for f in parts)-delta)
    if delta:
        assert 2*v[0]>len(w) and v[0]>=2
        assert v[0]>=sum(f[1]*(prod[0]//f[0]) for f in parts)
    else:
        assert v[0]==prod[0] and v[1]==prod[1]+prod[0]
    return kind


def frontier(w,cut):
    """Return product P, spare intervals, direct unit length and charged groups."""
    h=count(w,True)
    if h==1:
        return 1,[],len(w),[]
    a=w.count(w[-1])
    y=w[:-a]
    parts=list(blocks(y,True))
    spare=len(parts)<=a
    if spare and len(w)<=cut:
        return h,[(0,len(w))],0,[]
    P,intervals,length,groups=1,[],0,[]
    for i,j in parts:
        p,coords,l,sub=frontier(y[i:j],cut)
        P*=p
        intervals.extend((i+x,i+b) for x,b in coords)
        length+=l
        groups.extend(sub)
    if spare:
        groups.append(length)
        length=0
    return P,intervals,length,groups


def test_frontiers(w):
    from checks import lifts
    intervals=list(lifts(w))
    h=count(w,True)
    d=weak(w,1)
    hits=0
    for cut in range(len(w)+1):
        P,spares,length,groups=frontier(w,cut)
        assert P<=h and length*h<=2*(d-h)
        for l in groups:
            assert P*l<=2*h and P*l*l<=8*(d-h)
        if not count(w,False):
            continue
        assert sum(j-i>cut for i,j in intervals)<=len(spares)+len(groups)
        for i,j in spares:
            inside=sum(i<=p and q<=j for p,q in intervals)
            if inside<balance(w[i:j]):
                assert i>0 and w[i-1]==w[j-1]
                assert count(w[i:j-1],False)>0
                hits+=1
    return hits


if __name__=='__main__':
    totals=Counter()
    hits=0
    for n in range(1,9):
        kinds=Counter()
        for w in words(n):
            if count(w,True):
                kinds[audit(w)]+=1
                hits+=test_frontiers(w)
        print(n,sum(kinds.values()),dict(sorted(kinds.items())))
        totals.update(kinds)
        weak.cache_clear()
        count.cache_clear()
    assert set(totals)=={'leaf','11','12','21','22','23'}
    print('total',sum(totals.values()),dict(sorted(totals.items())))
    print('adjacency checks including all cutoffs',hits)
