"""Exact power margins and finite CRT tests for six.md. No prime distribution claim."""
from fractions import Fraction as F
from itertools import product
from math import gcd,prod

if not __debug__:
    raise SystemExit("Enable assertions")
a,l,r = F(".141"), F(".0015"), F(".014")
assert 6*a>F(5,6) and 7*a<1 and 216*l<F(".32606")
assert (F("2.694")+F(".32606"))/216<r
assert a*(6+6*r-6*l)<1
assert -3+8*r-4*l<-2+2*r-2*l and -2+7*r-2*l<-1+r-l
assert a*(6+2*r-6*l)<1 and a*(7+r-6*l)<1
print("prefix",6*a,"mean",6*a*l)
for j,theta in [(5,F(".295")),(6,F(".155"))]:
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
# Small disjoint pools, two labels per prime. Verify every mixed class,
# and check that projecting onto any five factors uses the passive multiplier.
pools = [(3,5),(7,11),(13,17),(19,23),(29,31),(37,41)]
n=0
for hs in product(*pools):
    q=prod(hs)
    seen=set()
    for ds in product((1,2),repeat=6):
        num=sum(q//h*d for h,d in zip(hs,ds))%q
        assert gcd(num,q)==1 and num not in seen
        seen.add(num)
        for i,h in enumerate(hs):
            assert num%h==q//h*ds[i]%h
            other=q//h
            assert num%other==h*sum(other//p*d for p,d in zip(hs,ds) if p!=h)%other
        n+=1
print("CRT tests",n)
