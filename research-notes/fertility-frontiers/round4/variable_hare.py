"""Exact rational checks of VARIABLE_HARE.md. Requires general_hare.py."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, factorial
from general_hare import dual, forward, mul, multiplier


@lru_cache(None)
def constants(d):
    if d==1:
        return [1,1],F(1,4),None,None
    old,eta,_,_=constants(d-1)
    delta=F(1,10000*d*d)
    b=[x*delta**i for i,x in enumerate(old)]
    gamma=eta*delta**(d-1)/10000
    eta=gamma*b[-1]/100
    center=mul(b+[0],[F(1,factorial(i)) for i in range(d+1)])
    return center,eta,delta,gamma


def realize(a,n):
    d=len(a)-1
    center,eta,delta,gamma=constants(d)
    assert all(abs(x-c*n**i)<=eta*n**i for i,(x,c) in enumerate(zip(a,center)))
    if d==1:
        assert a[1]>=2
        return [[a[1]]]
    spacing=F(n,10*d*d)
    p=[n]+[int((d-j+1)*spacing) for j in range(2,d+1)]
    for i in range(d):
        radius=int(gamma*n if i==0 else spacing/3)
        lo,hi=p[i]-radius,p[i]+radius
        def error(x):
            p[i]=x
            return mul(a,multiplier(p,d,-1))[d]
        assert error(lo)>=0>=error(hi)
        while hi-lo>1:
            mid=(lo+hi)//2
            if error(mid)>=0:
                lo=mid
            else:
                hi=mid
        p[i]=min((lo,hi),key=lambda x:abs(error(x)))
    h=p[1:]
    assert h==sorted(h,reverse=True) and min(h)>=0 and p[0]>=2+2*h[0]+sum(h)
    u=mul(a,multiplier(p,d,-1))
    assert u[-1]==0
    assert (n*delta).denominator==1
    return [p]+realize([1]+[u[i]-u[i-1] for i in range(1,d)],int(n*delta))


def test():
    divisor=1
    for d in range(2,21):
        center,eta,delta,gamma=constants(d)
        divisor*=delta.denominator
        assert eta<=F(1,factorial(d))
        for i,c in enumerate(center[1:],1):
            assert F(1,factorial(i))<=c<=F(2**i,factorial(i))
            assert i*c<=2*center[i-1]
        if d>4:
            continue
        n=divisor*ceil(10**(4*d)/eta**2)
        target=round(center[d]*n**d)
        a=[round(c*n**i) for i,c in enumerate(center)]
        g=list(range(1,d+2))
        a[-1]+=target-mul(a,g)[d]
        params=realize(a,n)
        assert a==dual(params)
        assert forward(g,params)==target
        print('Singleton construction, degree',d,'target digits',len(str(target)))
    print('Center and width inequalities checked in degrees 2 to 20')


if __name__=='__main__':
    test()
