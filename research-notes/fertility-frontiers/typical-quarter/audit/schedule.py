"""Two preceding lifts, exact schedule and centering checks."""
from fractions import Fraction as Q
from collections import defaultdict
from math import floor

if not __debug__:
    raise SystemExit("Enable assertions")


def schedule():
    N=200
    eta=Q(1001,1000)
    eps=Q(1,100000)
    u={i:(1+Q(3072,2**40))/(1-4*eta/(i+1)) for i in range(N,N+3)}
    v={N+1:4*eta*u[N+1]/((N+1)*(N+2))+Q(1,2**30*(N+1))}
    active=[]
    for k in range(N,2,-1):
        m=Q(k*(k+1),4)
        v[k]=eta*max(u[k+2]/m,Q(k-1,k-2)*v[k+1])
        assert v[k]*m>u[k+2]
        assert (k-2)*v[k]>(k-1)*v[k+1]
        if v[k]*m>eta*u[k+2]:active.append(k)
        u[k-1]=u[k]+v[k]
    A=Q(2825,1000)
    s,Y=Q(298,1000),Q(595,100)
    alpha,c=Q(5008,100000),Q(125,10000)
    a=Q(40,57)+eps+u[2]-1
    assert a<A and v[3]<A
    assert 1-Q(40,57)-2*eps>s
    assert 2*A+s<Y and 4*c<alpha<s/Y
    print("orders governed by the degree margin",active)
    print("log-count upper coefficient in millionths rounded up",-(-10**6*a//1))
    print("prime placement slack",Y-2*A-s)
    print("dyadic exponent",alpha,"row coefficient",c)


def moments(w):
    mass=sum(w.values())
    mean=Q(sum(x*c for x,c in w.items()),mass)
    return (mass, mean, *(sum(c*(x-mean)**i for x,c in w.items())/mass for i in (2,3)))


def lift(w,S):
    _,mu,_,_=moments(w)
    out=defaultdict(int)
    for x,c in w.items():
        for j in range(2,2+x+S-floor(mu)):
            out[j]+=c
    return out


def check():
    total=0
    for w in ({2:1,5:2},{1:2,3:7,5:5}):
        mass,mu,_,_=moments(w)
        for shift in range(8,13):
            t=shift+mu-floor(mu)
            h=lift(w,shift)
            _,m,V,C=moments(h)
            for second in range(32,41):
                s=second+m-floor(m)
                count,_,variance,_=moments(lift(h,second))
                assert count==mass*t*s
                assert variance==(s*s-1)/12+V/2+C/(3*s)-V*V/(4*s*s)
                total+=1
    print("centered two-lift mass and variance checks",total)


if __name__=='__main__':
    schedule()
    check()
