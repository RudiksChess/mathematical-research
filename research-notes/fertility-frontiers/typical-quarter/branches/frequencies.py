"""Exact power margins and finite CRT tests for frequencies.md. No prime distribution claim."""
from fractions import Fraction as F
from itertools import product
from math import gcd,prod

if not __debug__:
    raise SystemExit("Enable assertions")
a,l,r = F(".1414"), F(".0014"), F(".012")
assert 6*a>F(11,13) and 7*a<1 and 256*l<F(".35846")
assert (F("2.6616")+F(".35846"))/256<r
assert a*(6+6*r-6*l)<1
assert -3+8*r-4*l<-2+2*r-2*l and -2+7*r-2*l<-1+r-l
assert a*(6+2*r-6*l)<1 and a*(7+r-6*l)<1
print("prefix",6*a,"mean",6*a*l)
for j,theta in [(5,F(".293")),(6,F(".152"))]:
    start=a*(1+j*r-l)
    stop=1-a*j*(1-l)
    assert start<theta<stop
    print(j,"band",theta,"start slack",theta-start,"end slack",stop-theta)
for shared in range(3,7):
    for c in range(shared+1):
        for omit in range(12+1):
            if c+omit<shared:
                continue
            if 12-c-omit<=7:
                assert -(1-r)*(shared-c)-l*shared<0
            else:
                k=min(c,6-shared)
                assert shared+k+omit>=6
                assert a*(12-shared-k-omit+6*r-6*l)<1
for j,ell,t in [(5,1,".133"),(6,1,".132"),(6,2,".273")]:
    margin=a*(ell-j*(r-l))-F(t)
    assert margin>0 and F(t)<a*(2*j-ell)-1
    print("shared cutoff",j,ell,t,"margin",margin)

# Compare local phases as integer vectors modulo 1+z+...+z^(h-1).
from collections import Counter
def check(h,A,B,r,s,D,k):
    direct=Counter()
    rhs=Counter()
    for y in range(1,h):
        x=(k+A*y)*pow(B,-1,h)%h
        if x:
            for d,e in product(D,repeat=2):
                direct[(s*y*e-r*x*d)%h]+=1
    for d,e in product(D,repeat=2):
        x=-k*pow(B,-1,h)*r*d%h
        y=-k*pow(A,-1,h)*s*e%h
        if (A*r*d-B*s*e)%h==0: rhs[x]+=h
        rhs[x]-=1
        rhs[y]-=1
        if k%h==0: rhs[0]+=1
    assert len({direct[i]-rhs[i] for i in range(h)})==1
n=0
for h in (3,5,7,11):
    for A,B,r,s in product(range(1,min(h,5)),repeat=4):
        for k in range(h):
            check(h,A,B,r,s,{1,2,h-1},k)
            n+=1
print("local phase checks",n)
