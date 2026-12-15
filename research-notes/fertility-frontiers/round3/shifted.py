"""Tortoise witnesses from divisors of 4f-1. Python 3.9+, no dependencies."""
import argparse
from collections import Counter
from math import isqrt


def divisor(f):
    """Find the largest eligible divisor. Trial division is only for examples."""
    n=4*f-1
    for q in range(isqrt(n),4,-1):
        if n%q==0:
            return q
    return None


def wrap(w,j):
    """Multiply the tortoise cut series by (1-t)^(-j)."""
    assert j>=0 and w.count(max(w))==1 and w[-1]==max(w)
    m=w[-1]
    r=j//2
    return (tuple(range(m+2*r-1,m,-2))+w+
            (m,)*(j%2)+tuple(range(m+2,m+2*r+1,2)))


def lift(w):
    return w+(max(w)+1,)


def tower(f):
    if f < 2:
        return (1,) if f else (2,1)
    return lift(wrap((1,),f-2))


def seed(f,q=None):
    if f<0:
        raise ValueError('expected f >= 0')
    if f<=1:
        return tower(f)
    if q is None:
        q=divisor(f)
    if q is None:
        return tower(f)
    n=4*f-1
    if q<5 or q*q>n or n%q:
        raise ValueError('need q | 4f-1 and 5 <= q <= sqrt(4f-1)')
    L=n//q
    if L==q+2:
        w=tower((q+1)//2)
        m=max(w)
        return lift(tuple(x+m for x in w)+w)
    b=(q-5)//2
    c=(L-q-6)//4
    w=lift(wrap(lift(wrap((1,2),b)),c))
    assert len(w)==(q+L)//4
    return w


def complete(k,w):
    if k<2:
        raise ValueError('need k >= 2')
    counts=Counter(w)
    m=max(w)+1
    out=[m]*k+list(w)+[m+1]*k
    new=m+2
    for x,r in counts.items():
        if r<k:
            out.extend([x]*(k-r))
            out.extend([new]*k)
            new+=1
    return tuple(out)


def count(w):
    """Iterative dynamic program at the last maximum. For short cases only."""
    n=len(w)
    table=[[0]*(n+1) for _ in range(n+1)]
    for i in range(n+1):
        table[i][i]=1
    for i in range(n-1,-1,-1):
        m=-1
        last=i
        for j in range(i,n):
            if w[j]<m:
                continue
            if w[j]>m:
                m=w[j]
                last=i
            table[i][j+1]=sum(table[i][l]*table[l][j] for l in range(last,j+1))
            last=j+1
    return table[0][n]


def test():
    total=0
    for q in range(5,54,2):
        for diff in range(2,75,4):
            f=q*(q+diff)//4+1
            w=seed(f,q)
            assert count(w)==f and max(Counter(w).values())<=2
            total+=1
    print(total,'shifted divisor seed checks')
    post=0
    for f in range(41):
        for k in [2,3]:
            w=complete(k,seed(f))
            assert set(Counter(w).values())=={k} and count(w)==f
            post+=1
    print(post,'uniform checks (includes fallback cases)')
    for f in (1031,1373,10007,20011,50021):
        q=divisor(f)
        if q is not None:
            w=seed(f,q)
            if len(w)<=200:
                assert count(w)==f
                print('f',f,'q',q,'length',len(w))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('f',type=int,nargs='?')
    parser.add_argument('-q',type=int,help='optional divisor of 4f-1')
    parser.add_argument('-k',type=int,help='complete to this uniform multiplicity')
    parser.add_argument('--count',action='store_true')
    args=parser.parse_args()
    if args.f is None:
        test()
    else:
        if args.f<0:
            parser.error('expected f >= 0')
        q=args.q if args.q is not None else (divisor(args.f) if args.f else None)
        w=seed(args.f,q)
        print('Divisor',q)
        if args.k is not None:
            w=complete(args.k,w)
        print('Length',len(w))
        print('Target',*w)
        if args.count:
            print('Tortoise count',count(w))
