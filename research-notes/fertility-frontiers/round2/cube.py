"""Hare witnesses with O_k(f^(1/3)) length. Python 3.9+ with short_hare.py."""
from math import isqrt
from collections import Counter
from argparse import ArgumentParser
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from short_hare import count, wrap, uniformize, seed as fallback


def icbrt(x):
    """Integer cube root by bisection."""
    lo,hi = 0,1 << ((x.bit_length()+2)//3)
    while hi-lo>1:
        mid=(hi+lo)//2
        if mid**3 <= x:
            lo=mid
        else:
            hi=mid
    return lo


def constants(q):
    return q*(q+3)//2+1, q*(q*q+6*q+11)//6+q+2


def params(f, q):
    """Attempt to encode f with odd q >= 5, returning (q,b,h,c)."""
    assert q>=5 and q%2
    D,E=constants(q)
    def peak(v):
        return E+(v+1)*D+q*v*(v+3)//2
    v=(f-E-D)%q
    if peak(v)<f:
        lo,hi=0,1
        while peak(v+hi*q)<f:
            lo,hi=hi,hi*2
        while hi-lo>1:
            j=(lo+hi)//2
            if peak(v+j*q)<f:
                lo=j
            else:
                hi=j
        v+=hi*q
    assert (peak(v)-f)%q == 0
    r=(peak(v)-f)//q
    c=max(2,(isqrt(9+8*r)-3)//2)
    if c*(c+3)//2<r:
        c+=1
    h=c*(c+3)//2-r
    b=v-c
    if b>=3*h+2:
        return (q,b,h,c)
    return None


def choose(f):
    """Optional larger q improve constants. The last choice is guaranteed for f>=80^3."""
    assert f>=0
    root=icbrt(f)
    for divisor in [1,2,3,4,6,8,10,12,16]:
        q=(root//divisor-1)//2*2+1
        if q>=5:
            p=params(f,q)
            if p:
                return p
    assert f<80**3
    return None


def lift(w):
    return w+(max(w)+1,)


def correction(w, h):
    for _ in range(h):
        x=max(w)+1
        w=(x+1,x)+w+(x+2,x+2)
    return w


def seed(f):
    p=choose(f)
    if not p:
        return fallback(f)
    q,b,h,c=p
    # q-3 is even so start with a singleton
    w=lift(correction(wrap((1,),q-5),1))
    w=lift(correction(wrap(w,b-3*h),h))
    w=lift(wrap(w,c))
    assert len(w)==q+b+c+h+3
    return w


def test():
    checked=0
    for f in [*range(1,10001), *range(80**3,80**3+10000), *[10**i+3 for i in range(6,60)]]:
        if f>=80**3:
            root=icbrt(f)
            p=params(f,(root//16-1)//2*2+1)
            assert p
        else:
            p=choose(f)
        if p:
            q,b,h,c=p
            D,E=constants(q)
            assert E+(b+c+1)*D+q*(b*(b+3)//2+b*c+h)==f
            checked+=1
    print(checked,'cubic parameter identities')
    examples=[f for f in range(100,1000) if choose(f)][:50]+[10007,50021,100003,512003]
    for f in examples:
        w=seed(f)
        print(f, choose(f),len(w)) if f>=10000 else None
        assert max(Counter(w).values())<=2 and count(w)==f
    for f in examples[:3]:
        for k in (2,3):
            u=uniformize(k,seed(f))
            assert set(Counter(u).values())=={k} and count(u)==f
    print(len(examples),'seed and six uniform checks passed.')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('f',type=int,nargs='?')
    parser.add_argument('-k',type=int)
    parser.add_argument('--count',action='store_true')
    args=parser.parse_args()
    if args.f is None:
        test()
    else:
        w=seed(args.f)
        if args.k is not None:
            w=uniformize(args.k,w)
        print('Parameters',choose(args.f))
        print('Length',len(w))
        print('Target',*w)
        if args.count:
            print('Hare count',count(w))
