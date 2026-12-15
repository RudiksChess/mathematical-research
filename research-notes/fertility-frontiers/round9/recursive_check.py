"""Finite arithmetic replay of recursive.md. Python 3.9+, standard library only.

The toy markers are tested for injectivity directly. No asymptotic size,
sieve-density or second-moment estimates are tested here.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import accumulate, combinations
from math import comb, gcd, isqrt, lcm, prod


def prime(p):
    return p > 2 and p % 2 == 1 and all(p % d for d in range(3,isqrt(p)+1,2))


def mul(x,y):
    assert len(x)==len(y)
    return tuple(sum(x[i]*y[j-i] for i in range(j+1)) for j in range(len(x)))


def shifted_lift(g,s):
    assert s>=2
    x=mul(g,tuple(comb(s+j-1,j) for j in range(len(g))))
    return tuple(accumulate(x[1:]))


def offset(g):
    b,d,e=g[:3]
    return Q(e)-Q(d*(d+b),2*b)


def mod(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p


def signed(x,p):
    r=mod(x,p)
    assert r
    return min(r,p-r)


@dataclass(frozen=True)
class Label:
    P: int
    v: int
    g: tuple
    children: tuple = ()


def seed(p):
    # Before the lift the polynomial in z is z^(h-1)+z^h.
    h=(p+1)//2
    exps=list(range(2,h+1))+list(range(2,h+2))
    g=tuple(sum(comb(i+j-1,j) for i in exps) for j in range(8))
    assert g[:2]==(p,(p*p+6*p+1)//4)
    return Label(p,1,g)


def combine(group):
    g=(1,)+(0,)*(len(group[0].g)-1)
    for w in group:
        assert gcd(g[0],w.g[0])==1
        g=mul(g,w.g)
    b,d=g[:2]
    k=offset(g)
    assert gcd(d,b)==1 and k>0 and k.denominator==b
    assert k/b==sum(offset(w.g)/w.g[0] for w in group)
    assert b==prod(w.P*w.v for w in group)
    assert d==sum((b//w.g[0])*w.g[1] for w in group)
    return g


def extend(group,P,v):
    g=combine(group)
    b,d,e=g[:3]
    a=P*v
    s,r=divmod(a-d,b)
    assert not r and s>=2 and v<P and a%2 and gcd(a,b)==1
    k=offset(g)
    assert gcd(k.numerator,a)==1
    y=shifted_lift(g,s)
    assert y[0]==a and y[1]==a+e+s*d+b*s*(s+1)//2
    assert y[1]==Q(a*a,2*b)+Q(3*a,2)+k
    assert gcd(a,y[1])==1 and y[1]%a==mod(k,a)
    assert signed(Q(y[1],v),P)==signed(k/v,P)
    return Label(P,v,y,group)


def decoder(level,cutoff,previous=None):
    """Decode a product offset only, without the original list of factors."""
    table={}
    for w in level:
        assert w.v<w.P and gcd(w.v,w.P)==1
        if previous:
            z=offset(combine(w.children))/w.v
            assert z.denominator==w.v*prod(y.g[0] for y in w.children)
            assert gcd(w.v,lcm(*range(1,cutoff+1)))==1
        else:
            z=Q(w.g[1])
        key=w.P,signed(z,w.P)
        assert key not in table
        table[key]=z
    markers={w.P for w in level}
    def recover(k):
        b=k.denominator
        labels=[]
        for P in sorted(markers):
            if b%P:
                continue
            value=(-2*k.numerator)*pow(b//P,-2,P)%P
            # The signed class is obtained by squaring the dictionary keys.
            roots=[r for p,r in table if p==P and r*r%P==value]
            assert len(roots)==1
            z=table[P,roots[0]]
            if previous:
                v=z.denominator
                for d in range(2,cutoff+1):
                    while v%d==0:
                        v//=d
                child=previous(z*v)
                labels.append(extend(child,P,v))
            else:
                labels.append(seed(P))
        assert b==prod(w.g[0] for w in labels)
        return tuple(labels)
    return recover


def run():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    top=100000000000031
    assert all(map(prime,(5,11,1009,1013,top)))
    base=tuple(seed(p) for p in (5,11))
    first=tuple(extend((q,),p,v) for p,vs in [(1009,[131,241]),(1013,[113,223])]
                for v in vs for q in base)
    recover0=decoder(base,1)
    recover1=decoder(first,11,recover0)
    second=[]
    groups={}
    avoid=lcm(*range(1,1014))
    for a,b in combinations(first,2):
        if gcd(a.g[0],b.g[0])!=1:
            continue
        group=(a,b)
        g=combine(group)
        assert recover1(offset(g))==group
        groups.setdefault(g[0],set()).add(offset(g))
        # Choose v in the required progression and enforce the prime cutoff.
        t,d=g[:2]
        start=d*pow(top,-1,t)%t
        v=next(v for v in range(start,top,t) if v>1013 and
               gcd(v,avoid*offset(g).numerator)==1)
        second.append(extend(group,top,v))
    assert len(groups)==4 and all(len(s)==4 for s in groups.values())
    recover2=decoder(second,1013,recover1)
    for w in second:
        assert recover2(offset(w.g))==(w,)
    print('Base labels',len(base),'first level',len(first),'second level',len(second))
    print('First-level products and numbers of distinct offsets')
    for b,ks in sorted(groups.items()):
        print(b,len(ks))
    print('Nested recoveries from the product offset alone',len(second))
    print('Exact retained coefficients at the three levels',len(base[0].g),
          len(first[0].g),len(second[0].g))
    print('Toy scales only. No asymptotic estimates tested.')


if __name__=='__main__':
    run()
