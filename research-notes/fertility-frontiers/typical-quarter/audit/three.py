"""Three recent lifts. Exact budgets and third-cumulant identity."""
from collections import defaultdict
from fractions import Fraction as F
from math import floor

if not __debug__:
    raise SystemExit("Enable assertions")


def schedule():
    N=200
    eta=F(1001,1000)
    B={i:(1+F(3072,2**40))/(1-4*eta/(i+1)) for i in range(N,N+3)}
    v={N+1:4*eta*B[N+1]/((N+1)*(N+2))+F(1,2**30*(N+1))}
    losses=[]
    active=[]
    for k in range(N,2,-1):
        m=F(k*(k+1),4)
        r=v[k+1]
        pos=F(k-1,k-2)*r
        if 5<=k<=198:
            s=v[k+2]
            threshold=max(B[k+3]/m,(B[k+3]+(k-1)*r-s)/(m+k-3))
            v[k]=eta*max(pos,threshold)
            loss=max(F(0),2*r-s-(k-3)*(v[k]-r))
            assert loss<s
            assert v[k]*m>B[k+3]+loss
            if loss:
                losses.append((k,-(-10**6*loss//1)))
        else:
            threshold=B[k+2]/m
            v[k]=eta*max(pos,threshold)
            assert v[k]*m>B[k+2]
        assert (k-2)*v[k]>(k-1)*r
        if pos>=threshold:
            active.append(k)
        B[k-1]=B[k]+v[k]
    A,s,Y=F(2793,1000),F(298,1000),F(5885,1000)
    alpha,c=F(5063,100000),F(1265,100000)
    eps=F(1,100000)
    a=F(40,57)+eps+B[2]-1
    assert a<A and v[3]<A
    assert 1-F(40,57)-2*eps>s
    assert 2*A+s<Y and 4*c<alpha<s/Y
    print("positive losses, order and ceiling in millionths",losses)
    print("orders governed by position margin",active)
    print("log-count coefficient upper bound in millionths",-(-10**6*a//1))
    print("relative duplicate exponent margin",Y-2*A-s)
    print("dyadic exponent",alpha,"row coefficient",c)


def cumulants(w):
    mass=sum(w.values())
    mean=F(sum(x*c for x,c in w.items()),mass)
    V,C,D=[sum(c*(x-mean)**i for x,c in w.items())/mass for i in (2,3,4)]
    return mass,mean,V,C,D-3*V*V


def lift(w,S):
    h,mu,V,C,D=cumulants(w)
    out=defaultdict(int)
    for x,c in w.items():
        for j in range(2,2+x+S-floor(mu)):
            out[j]+=c
    m=S+mu-floor(mu)
    b,_,variance,third,_=cumulants(out)
    assert b==h*m
    assert variance==(m*m-1)/12+V/2+C/(3*m)-V*V/(4*m*m)
    assert third==m*V/4+C/2+D/(4*m)-V*C/(2*m*m)+V**3/(4*m**3)
    return out


def check():
    cases=0
    for w in ({2:1,5:2},{1:2,3:7,5:5},{2:3,7:5,8:1}):
        for u in range(9,12):
            one=lift(w,u)
            for t in range(20,24):
                two=lift(one,t)
                for r in range(40,45):
                    lift(two,r)
                    cases+=1
    print("exact sequences of three lifts",cases)


if __name__=='__main__':
    schedule()
    check()
