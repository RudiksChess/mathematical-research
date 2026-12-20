"""Three finite tests for middle.md. Python 3.9+, standard library."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import comb, prod, isqrt
from pathlib import Path
import importlib.util

if not __debug__:
    raise SystemExit("Enable assertions")

path = Path(__file__).resolve().parents[1] / 'frontiers' / 'middle.py'
spec = importlib.util.spec_from_file_location('prior', path)
prior = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)


def isprime(a):
    return a >= 2 and all(a % d for d in range(2, isqrt(a)+1))


def donor(q):
    return prior.join([comb(q-3,i) for i in range(q-2)], [1])


def crt():
    n = 10**9
    primes = []
    for q in range(5,200):
        if isprime(q):
            primes.append(q)
            if prod(primes)>5*n:
                break
    D = prod(primes)
    C = 100*(1+sum(q*q for q in primes))
    assert 5*n < D and C*D//n + 1 < n
    for q in primes:
        g = donor(q)
        assert g[:2] == (q,(q*q+q+2)//2)
    assert donor(5)[:3] == (5,16,25)
    targets = [p for p in range(n+1,n+1000,2) if isprime(p)]
    for p in targets:
        k = (C*D+p-1)//p
        r = {q:k*p*pow(donor(q)[1]*(D//q),-1,q)%q for q in primes}
        if sum(r.values())%2==0:
            r[5]+=5
        diff = F(k*p,D)-3-sum(m*(2+F(donor(q)[1],q)) for q,m in r.items())
        assert diff.denominator==1
        if diff%2:
            r[7]+=7
            r[5]+=5
            diff-=69
        assert diff%2==0 and diff>=52 and sum(r.values())%2==1
        linear=[]
        for add in (0,10):
            r[5]+=add
            s = int(diff)//2 - 26*int(add>0)
            u = [comb(2*(s+sum(r.values())),j) for j in range(3)]
            for q in primes:
                for j in range(r[q]):
                    u = prior.mul(u,donor(q),3)
            h, d = prior.join(u,[1],2)
            assert h*D == k*p*u[0] and 1 <= k < n
            assert sum(t for t in targets if h%t==0)==p
            linear.append(F(d,u[0]))
        assert linear[1]-linear[0]==F(74,5)
        assert any(v.numerator%p for v in linear)
    print("CRT and second-coefficient switches",len(targets),"targets, D",D)


@lru_cache(None)
def slots(w,j,m):
    if not j:
        return int(not w)
    return sum(fertility(w[:i],m)*slots(w[i:],j-1,m) for i in range(len(w)+1))


@lru_cache(None)
def fertility(w,m):
    if not w:
        return 1
    x=max(w)
    if w[-1]!=x:
        return 0
    if m==1:
        return sum(fertility(w[:i],1)*fertility(w[i:-1],1)
                   for i in range(len(w)) if x not in w[i:-1])
    i=w.count(x)
    if w[-i:]!=(x,)*i:
        # For general suffixes, at most m-1 early maxima plus a terminal run
        # could occur. Determine slots through the first emission instead.
        return via_gaps(w,m)
    return slots(w[:-i],min(i,m)+1,m)


def via_gaps(w,m):
    # At most three copies per label. Only a third occurrence at capacity
    # two can emit an early maximum, after which smaller outputs could occur.
    x=max(w)
    if m!=2 or w.count(x)!=3 or w[-2:]!=(x,x):
        return 0
    i=w.index(x)
    return slots(w[:i],3,m)*fertility(w[i+1:-2],m)


def combine(u,v,a):
    u=tuple(x+max(v) for x in u)
    return u+v+(max(u)+1,)*a


def pad(w,extra):
    assert extra>=0 and extra%2==0
    for j in range(extra//2):
        w=combine(w,(1,),1)
    return w


def relabel(w,slots,j):
    ct=Counter(w)
    labels=[x for x in sorted(ct) if ct[x]==1]
    assert len(labels)==len(slots)
    d={x:y*1000 for x,y in zip(labels,slots)}
    for x in sorted(ct,reverse=True):
        if x not in d:
            d[x]=d[next(y for y in labels if y>x)]-100*j+x
    assert list(map(d.get,sorted(ct)))==sorted(d.values())
    return tuple(map(d.get,w))


def closure():
    u=combine((2,2,2),(1,),3)
    assert fertility(u,1)==1 and fertility(u,2)==5
    w1=relabel(pad(u,6),range(1,8),1)
    w2=relabel(pad(combine(u,u,3),4),range(1,7),2)
    w3=relabel(pad(u,2),range(4,7),3)
    w4=relabel(pad(u,2),range(1,4),4)
    assert max(w1)>max(w2) and max(w3)>max(w4)
    v=w1+w2+(8000,)*3+w3+w4+(7000,)*2+(9000,)*3
    assert set(Counter(v).values())=={3}
    c=fertility(v,2)
    d=slots(v,2,2)-2*c
    assert c%5==0 and d%5 and fertility(v,1)==1 and fertility(v,3)>0
    print("Direct closure length",len(v),"T",fertility(v,1),"middle",c,"linear",d)
    return c,d


def separate():
    # A single small probe need not meet the primorial bound. Check strong
    # separation experimentally on 16 seed histories with the direct closure.
    u=donor(5)
    def scaled(g,d):
        return prior.mul(g,[comb(d,i) for i in range(d+1)],1000)
    v1=scaled(u,6)
    v2=scaled(prior.join(u,u),4)
    v3=scaled(u,2)
    v=prior.join(prior.join(v1,v2),prior.join(v3,v3,copies=2))
    assert v[:2]==(closure_value[0],closure_value[1])
    hits=set()
    for bits in product([prior.A,prior.B],repeat=4):
        u=prior.comb_record(bits)
        for j in range(51,0,-1):
            u=prior.join(u,v,j)
        hits.add(u[0])
    assert len(hits)==16
    print("Distinct scalars from 16 test histories",len(hits))


if __name__=='__main__':
    crt()
    closure_value=closure()
    separate()
