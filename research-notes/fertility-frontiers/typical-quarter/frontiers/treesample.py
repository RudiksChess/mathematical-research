"""A two-level complete branching census, then a deeper exact tree sample."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit"))
from balanced import join, pad, lift, times, variance, weak, count
from distinct import direct, extend

A=(2,3,4,5,1,6,7,8,9)
B=(2,3,1,4,5,6,7,7,8)
a=[weak(A,i) for i in range(6)]
b=[weak(B,i) for i in range(6)]


def prime(n):
    # Sorenson and Webster, Theorem 1.1, arXiv 1509.00864
    assert 37<n<318665857834031151167461
    d=n-1
    while d%2==0:
        d//=2
    for base in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(base,d,n)
        k=d
        if x==1:
            continue
        while k<n-1 and x!=n-1:
            x=x*x%n
            k*=2
        if k==n-1:
            return False
    return True


def raised(w,s):
    u=pad(w,s)
    return u+(max(u)+1,)


def check(s,t,r,p,e):
    words=[raised(join(A,B),j) for j in (s,t)]
    w=pad(join(*words),r)
    assert weak(w,1)==p and weak(w,2)==e
    assert count(w,False)>0
    z=w+(max(w)+1,)
    direct(z,[weak(z,i) for i in range(3)],2)
    print("direct witness",s,t,r,"p",p,"offset",e%p,"length",len(z))


def census():
    seed=times(a,b)
    roots=[(s,lift(seed,s)) for s in range(2,61)]
    units=[(s,x) for s,x in roots if gcd(*x[:2])==1]
    print("shifts",len(roots),"units",len(units))
    records=set()
    keys=set()
    sample=None
    tried=0
    hits=Counter()
    rows=set()
    for (s,x),(t,y) in combinations(units,2):
        if gcd(x[0],y[0])!=1:
            continue
        z=times(x,y)
        h,d=z[:2]
        assert gcd(h,d)==1
        K=variance(z)
        records.add((h,K,d%h))
        keys.add((h,K))
        for r in range(2,61):
            p=d+r*h
            assert h**6>p**5
            tried+=1
            if not prime(p):
                continue
            e=z[2]+r*d+(r*(r+1)//2)*h
            assert (2*h*e-K)%p==0
            if e%p:
                hits[p,e%p]+=1
                rows.add(p)
                if sample is None:
                    sample=(s,t,r,p,e)
    print("keys",len(keys),"records",len(records),"trials",tried)
    print("hits",sum(hits.values()),"pairs",len(hits),"rows",len(rows),
          "second moment",sum(i*i for i in hits.values()))
    print("range",min(rows),max(rows))
    assert sample
    check(*sample)


def deeper():
    # Lemma and direct checks of the two-root construction in audit/distinct.py.
    depth=8
    pair=[[weak(w,i) for i in range(depth+4)] for w in [A,B]]
    print("depth leaves bits(h) normalized keys shifts above five-sixths")
    for j in range(1,depth+1):
        z=times(*pair)
        h,d=z[:2]
        assert gcd(h,d)==1
        xs=[lift(z,s) for s in range(2,61)]
        keys={(x[0],variance(x)) for x in xs if gcd(*x[:2])==1}
        print(j,2**j,h.bit_length(),len(keys),sum(h**6>x[0]**5 for x in xs))
        left,_=extend(z)
        right,_=extend(z,left[0])
        pair=[left,right]


if __name__=='__main__':
    census()
    deeper()
