"""Construct a two-uniform target with specified positive H and T counts.

Usage: python3 rectangle.py --example 5 29 89 2 2 2
Arguments are b, h, ell, a, s, c. Run without arguments for the regression.
"""
from collections import Counter
from fractions import Fraction
from math import comb, gcd
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'round4'))
from progression import count, binary, tight, forward, inverse
from unified import shared, prime


def lift(w):
    return w + (max(w)+1,)


def wrap(w, r):
    """Multiply both cut series by z^r."""
    if r < 0 or r == 1:
        raise ValueError('a strict wrap requires r=0 or r>=2')
    if r % 2:
        x = max(w)+1
        w = (x,x)+w+(x+1,)
        r -= 3
    for _ in range(r//2):
        x = max(w)+1
        w = (x,)+w+(x+1,)
    return w


def constants(b):
    assert b >= 5 and b%2 and b != 7
    d = (b+1)//2
    D = (b*b+6*b+1)//4
    E = D + comb(d+1,3) + comb(d+2,3)
    K = E - Fraction(D*(D+b),2*b)
    assert K.denominator == b and gcd(b,D) == 1
    return D,E,K


def poly(b,x):
    D,E,K = constants(b)
    r,remainder = divmod(x-D,b)
    assert not remainder
    value = x + E + r*D + b*r*(r+1)//2
    assert value == Fraction(x*x+3*b*x,2*b)+K
    return value


def targets(b,h,ell,a,s,c):
    D,_,K = constants(b)
    assert a >= 2 and a & (a-1) == 0 and s >= a and s%2 == 0 and c >= 2
    assert h%2 and ell >= h and (ell-h)%(2*b) == 0
    r,rem = divmod(h-D,b)
    assert not rem and (r==0 or r>=2)
    dq = poly(b,h)+h*((ell-h)//b)
    dp = a*(a+3)//2+a*(s-a)
    n = a*dq+h*dp+a*h*c
    m = poly(b,ell)+ell*s
    assert 2*(n & -n) == a
    assert (b*n-a*int(b*K))%h == (b*m-int(b*K))%ell == 0
    return n,m


def recover(n,m,b,h,ell):
    """Try a given pair of divisors. Do not rely on primality."""
    a = 2*(n & -n)
    D,_,K = constants(b)
    if h%2==0 or ell<h or (ell-h)%(2*b) or (h-D)%b or h<D or h==D+b:
        return None
    s,rem = divmod(m-poly(b,ell),ell)
    if rem or s%2 or s<a:
        return None
    dq = poly(b,h)+h*((ell-h)//b)
    dp = a*(a+3)//2+a*(s-a)
    c,rem = divmod(n-a*dq-h*dp,a*h)
    if rem or c<2:
        return None
    assert targets(b,h,ell,a,s,c) == (n,m)
    return a,s,c


def build(b,h,ell,a,s,c):
    n,m = targets(b,h,ell,a,s,c)
    D,E,K = constants(b)
    w = lift(wrap((1,2),(b+1)//2-3))
    q = shared(lift(wrap(w,(h-D)//b)),(ell-h)//(2*b))
    p = shared(lift(tight(list(range(1,a)))),(s-a)//2)
    p = tuple(x+max(q) for x in p)
    q = q[:-1]+p[-1:]
    v = lift(q+p)
    low = list(range(1-c,0))
    if len(low)%2==0:
        low[0] = low[1]
    u = lift(v+tight(low))
    singles = sorted(x for x,k in Counter(u).items() if k==1)
    if len(singles)%2==0:
        singles = [min(u)-1]*2+singles
    x = max(u)+1
    z = (x,)+u+(x,)+tight(singles)+(x+1,x+1)
    assert set(Counter(z).values())=={2} and len(z)<=2*(len(q)+s+c)+8
    ranks = {x:i for i,x in enumerate(sorted(set(z)),1)}
    return w,q,p,v,u,tuple(ranks[x] for x in z)


def check(params, replay=False):
    b,h,ell,a,s,c = params
    n,m = targets(*params)
    D,E,K = constants(b)
    assert recover(n,m,b,h,ell)==(a,s,c)
    w,q,p,v,u,z = build(*params)
    for hare in (True,False):
        assert (count(w,hare),binary(w,hare),binary(lift(w),hare)-D)==(b,D,E)
    assert (count(q,True),count(q,False))==(h,ell)
    assert (binary(q,True),binary(q,False))==(poly(b,h)+h*((ell-h)//b),poly(b,ell))
    assert (count(p,True),count(p[:-1],False),binary(p[:-1],False))==(a,1,s)
    assert (count(v,True),binary(v,True),count(v,False))==(a*h,n-a*h*c,m)
    assert (binary(u,True),count(u,False))==(n,m)
    for hare,total in ((True,n),(False,m)):
        assert count(z,hare)==total
        if replay:
            xs = list(inverse(z,hare))
            assert len(xs)==len(set(xs))==total
            assert all(forward(x,hare)==z for x in xs)
    count.cache_clear()
    print(*params,n,m,len(z),int(replay),sep='\t')
    return z


def test():
    print('b','h','ell','a','s','c','H','T','length','replay',sep='\t')
    # All nine pairings of two triples of primes.
    rows = (2549,2897,3187)
    cols = (1283,2351,2707)
    assert all(map(prime,rows+cols))
    for n in rows:
        for m in cols:
            a,s,c = recover(n,m,5,29,89)
            check((5,29,89,a,s,c), replay=True)
    for b in (5,9,11,13,15,17,21,25):
        D,_,K = constants(b)
        h = next(x for x in range(D+2*b,D+200*b,b) if prime(x))
        ell = next(x for x in range(h+2*b,h+200*b,2*b) if prime(x))
        for a in (2,4,8):
            check((b,h,ell,a,a+2,3),replay=(b==5 and a==2))
    for b in range(9,3000,2):
        D,_,K = constants(b)
        h = D+(3 if D%2==0 else 2)*b
        assert h%2 and (poly(b,h+2*b)-poly(b,h))%2
        assert recover(*targets(b,h,h+2*b,2,4,2),b,h,h+2*b)==(2,4,2)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--example',nargs=6,type=int)
    args = parser.parse_args()
    if args.example:
        print(*check(args.example))
    else:
        test()
