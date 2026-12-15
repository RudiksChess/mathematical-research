"""One-divisor sufficient condition. Python >=3.9, run with assertions."""
from collections import defaultdict,Counter
from math import gcd,prod,comb
from functools import cache

POWERS = (64,81,25,49,11,13,17)
M = prod(POWERS)
CAP = 20000


def mul(x,y,n):
    assert len(x)>=n and len(y)>=n
    return tuple(sum(x[i]*y[k-i] for i in range(k+1)) for k in range(n))


def shift(x,k):
    assert k>=0
    return mul(x,[1]+[comb(k+i-1,i) for i in range(1,len(x))],len(x))


def lift(x):
    return tuple(sum(x[1:k+2]) for k in range(len(x)-1))


def correction(x):
    return tuple(u+sum(x[:max(i-1,0)]) for i,u in enumerate(x))


def generate():
    units = defaultdict(dict)
    rows = defaultdict(dict)

    def put(x,tree):
        if x[1]<=CAP:
            units[x[0]].setdefault(x,tree)

    def keep(x,tree):
        a,b=x[:2]
        if M%a==0 and gcd(a,b)==1:
            rows[a].setdefault(b%a,tree)

    put(tuple(range(1,CAP.bit_length()+4)),1)
    for a in range(1,CAP+1):
        for x,tree in units[a].items():
            for k in range((CAP-x[1])//a+1):
                m=x[1]+k*a
                size=(CAP//m).bit_length()+1
                z=shift(x[:size+1],k)
                assert len(z)==size+1
                if a==1 or k!=1:
                    p=lift(z)
                    keep(p,('L',tree,k))
                    if p[1]+3*m<=CAP:
                        put(correction(shift(p,3)),('C',tree,k))
                if k>=3 and m<=CAP//2:
                    put(lift(correction(z)),('B',tree,k))
        if a==1:
            continue
        for b in range(2,min(a,CAP//a)+1):
            size=(CAP//(a*b)).bit_length()+1
            for x,left in units[a].items():
                if b*x[1]>CAP:
                    continue
                for y,right in units[b].items():
                    if b*x[1]+a*y[1]<=CAP:
                        put(mul(x,y,size),('J',left,right))

    for a in list(rows):
        for b in range(2,CAP//a+1):
            m=a*b
            if M%m or gcd(a,b)>1:
                continue
            for y,left in units[b].items():
                if gcd(y[1],b)>1:
                    continue
                for d,right in rows[a].items():
                    rows[m].setdefault((b*d+a*y[1])%m,('S',left,right))
    return rows


def evaluate(tree,size=2):
    """Recompute from the syntax, including the length and output type."""
    if tree==1:
        return tuple(range(1,size+1)),1,'U'
    op,t,k=tree
    if op in ('J','S'):
        x,n,i=evaluate(t,size)
        y,m,j=evaluate(k,size)
        assert i=='U' and j==('U' if op=='J' else 'P')
        if op=='S':
            x=shift(x,2)
            n+=2
        return mul(x,y,size),n+m+1,j
    x,n,i=evaluate(t,size+1)
    assert i=='U'
    if op=='B':
        assert k>=3
        return lift(correction(shift(x,k))),n+k+2,'U'
    assert op in ('L','C') and (k==0 or k>=2 or (k==1 and t==1))
    y=lift(shift(x,k))
    if op=='C':
        return correction(shift(y,3)),n+k+5,'U'
    return y,n+k+1,'P'


def classes(rows):
    for a,row in rows.items():
        for b,tree in row.items():
            (x,d),n,kind=evaluate(tree)
            assert kind=='P' and a==x and d%a==b and d<10**9 and n<10**6
    filters=defaultdict(set)
    for h in range(5,5002,2):
        if M%h or h==7:
            continue
        for a,row in rows.items():
            m=a*h
            if m>10**6 or M%m or gcd(a,h)>1:
                continue
            for g in ([1,7] if h==9 else [pow(4,-1,h)]):
                for b in row:
                    n=h*b
                    r=(n+a*((a*g-n)*pow(a,-1,h)%h))%m
                    assert r%a==n%a and r%h==a*g%h
                    filters[m].add(r)
    print('moduli and classes',len(filters),sum(map(len,filters.values())))
    d=[0]
    m=1
    for a in POWERS:
        mods=sorted((k for k in filters if m*a%k==0 and m%k),
                    key=lambda k:-len(filters[k])/k)
        d=[z for x in d for z in range(x,x+m*a,m)
           if gcd(z,a)==1 and not any(z%k in filters[k] for k in mods)]
        m*=a
        print(m,len(d))
    assert not d


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    r=generate()
    classes(r)
