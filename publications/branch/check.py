"""Finite computations for Sharp thresholds. Run with Python 3.9 or later."""
from itertools import combinations_with_replacement as multisets
from math import prod

if not __debug__:
    raise SystemExit("Enable assertions")


def f(x,m):
    return (x*x+2-3*pow(x,-2,m))*pow(48,-1,m)%m


def w(x,p):
    return (x*x+3*pow(x,-2,p))%p


def tuples(p,r):
    # V and w are even, so one sign per entry suffices.
    return multisets(range(1,(p+1)//2),r)


def corrections(p,r,h,v,squared):
    # For a fixed product, first-order deformation completely describes p^2.
    m = p*p if squared else p
    good = set()
    for t in tuples(p,r):
        P = prod(t)
        if P%p != h%p:
            P = -P
        if P%p != h%p:
            continue
        S = sum(f(x,m) for x in t)%m
        slopes = set(w(x,p) for x in t)
        if len(slopes)==1:
            S += (h*pow(P,-1,m)-1)*w(t[0],p)*pow(24,-1,m)
            mod = m
        else:
            mod = p
        good.update(j for j in range(r+1) if (v-S-2*j)%mod==0)
    print("r",r,"m",m,"target",(h,v),"corrections",sorted(good))
    return good


def obstructions():
    assert corrections(5,10,1,10,True) == set(range(1,10))
    a = corrections(5,7,2,11,True)
    b = corrections(7,7,3,1,False)
    assert min(a&b)==3
    a = corrections(5,6,1,1,True)
    b = corrections(7,6,1,5,False)
    c = corrections(13,6,1,17,True)
    assert (a,b,c)==({0,2,5},{1,2,3,4,5,6},{0,1,3,4,6})
    assert not a&b&c
    assert 25*7*169==29575
    assert [(2*22064-2)%m for m in (25,7,169)]==[1,5,17]


def low():
    for r,c in [(7,3),(8,1),(11,0)]:
        choices = [set(range(c+1))]
        for p in [5,7]:
            reg = set()
            for t in tuples(p,r):
                if len({w(x,p) for x in t})>1:
                    for sign in [-1,1]:
                        reg.add(((sign*prod(t))%p,sum(f(x,p) for x in t)%p))
            print("Missing regular pairs", r, p, sorted({(h,v) for h in range(1,p) for v in range(p)}-reg))
            local = [{j for j in range(c+1) if (h,(v-2*j)%p) in reg}
                     for h in range(1,p) for v in range(p)]
            choices = [a&b for a in choices for b in local]
        print("r",r,"c",c,"worst surviving choice count",min(map(len,choices)))
        assert all(choices)


def intermediate():
    for p in (11,13):
        good = {sum(f(x,p) for x in t)%p for t in tuples(p,6)
                if prod(t)%p in (2,p-2) and len({w(x,p) for x in t})>1}
        assert len(good)==p
        print("six factors with product 2 cover all sums mod",p)
    gaps = {}
    for p in range(17,512):
        if any(p%x==0 for x in range(2,p)):
            continue
        triples = {(x,y,pow(x*y,-1,p)) for x in range(1,p) for y in range(x,p)}
        vals = {sum(f(x,p) for x in t)%p for t in triples if len({w(x,p) for x in t})>1}
        gaps[p] = 2*len(vals)-p
    print("product-one regular triples, primes tested",len(gaps),"smallest 2|A|-p",min(gaps.values()))
    assert min(gaps.values())>0

    assert len(gaps) == 91
    assert 100*511**6 > 98*512**6
    assert 1000*4**7 < 512**4


if __name__ == "__main__":
    obstructions()
    low()
    intermediate()
