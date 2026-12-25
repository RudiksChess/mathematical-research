"""Integer checks for middle-growth.md."""
from collections import Counter
from itertools import product
from math import comb,prod

from middle_power import Q, counts, clear, direct, inputs, join, tight
from small import unit


def W(a):
    w=unit(a)
    x=max(w)+3
    return tuple(i+2 for i in w)+(2,x,1,x,x)


def E(a,c):
    return Q(join(W(a),unit(c),1))


def F(a,c):
    return join(E(a,c),(1,),2)


def P(a,c):
    return (a+2)*(a+2*c+7)//2+3


def value(b,pairs):
    return (b+2)*prod(P(a,c) for a,c in pairs)


def build(K,b,pairs,twice):
    r=len(pairs)+1
    w=join((2,1,2) if twice else E(*pairs[0]),W(b),1)
    for pair in pairs[0 if twice else 1:]:
        w=join(w,F(*pair),1)
    freq=Counter(w)
    assert sum(c==2 for c in freq.values()) == 2*r-3+2*twice
    d=2*r+3
    L=K-r-d-1
    gap=L-sum(c==1 for c in freq.values())
    assert gap>=0
    if gap%2:
        w=join(w,(1,1),1)
    for _ in range(gap//2):
        w=join(w,(1,),1)
    while sum(c==2 for c in Counter(w).values()) < d:
        w=Q(w)
    freq=Counter(w)
    s=sorted(x for x,c in freq.items() if c==1)
    e=sorted(x for x,c in freq.items() if c==2)
    assert len(s)==L and len(e)==d and e[-2]>max(s)
    i=2 if len(s)%2 else 1
    out=w+tight(s+e[i:-1])+tight(s+e[:i])+(e[-1],)+(max(w)+1,)*3
    assert len(out)==3*K and set(Counter(out).values())=={3}
    return out


def family(K,r,params,twice=False):
    ref=None
    vals=set()
    for p in params:
        b,*args=p
        pairs=list(zip(args[::2],args[1::2]))
        w=build(K,b,pairs,twice)
        actual=tuple(counts(w,m) for m in (1,2,3))
        assert actual==(1,(1+twice)*value(b,pairs),(1+twice)*3**r)
        vals.add(actual[1])
        record=tuple(direct(w,m,4) for m in (1,3))
        if ref is None:
            ref=record
        assert record==ref
        clear()
    print("K",K,"H",(1+twice)*3**r,"lists",len(params),"distinct M",len(vals),"range",min(vals),max(vals))


def check_proper_cuts():
    seen=set()
    for w in inputs([3]*3):
        for i in range(len(w)):
            for j in range(i+1,len(w)+1):
                seen.add(w[i:j])
    checked=0
    for w in seen:
        if counts(w,3):
            checked+=1
            assert 2*direct(w,3,1)[1] >= len(w)-1
    clear()
    print("Positive hare words with proper-cut bound",checked)


if __name__=="__main__":
    check_proper_cuts()
    for a in range(1,10):
        assert direct(W(a),2,1)==(a+2,comb(a+2,2)+3)
        for c in range(1,10):
            assert direct(E(a,c),2,1)==(0,P(a,c))
            assert direct(E(a,c),3,1)==(0,3)
            assert tuple(counts(F(a,c),i) for i in (1,2,3))==(1,P(a,c),3)
            clear()
    print("Block parameters checked",81)
    for r in (2,3,4):
        params=list(product((1,3),repeat=2*r-1))
        if r==4:
            params=params[::19]
        family(14*r,r,params)
        family(14*r+1,r,params[:3])
        family(14*r+2,r,params[:3],True)
    for r in (2,3):
        vals=Counter()
        for p in product(range(1,22,2),repeat=2*r-1):
            vals[value(p[0],zip(p[1::2],p[2::2]))]+=1
        print("Arithmetic r",r,"lists",sum(vals.values()),"distinct",len(vals),
              "largest multiplicity",max(vals.values()))
