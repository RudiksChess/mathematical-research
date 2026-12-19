"""Supersolution for the mixed grammar, using upper rational powers."""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise SystemExit("Enable assertions")

@lru_cache(None)
def weight(r):
    # First k with (k / scale)^25 >= r^(-47).
    scale=10**9
    n=scale**25*r.denominator**47
    d=r.numerator**47
    lo,hi=0,scale
    while hi-lo>1:
        m=(lo+hi)//2
        if m**25*d>=n: hi=m
        else: lo=m
    assert lo**25*d<n<=hi**25*d
    return F(hi,scale)

def cost(r):
    return sum(weight(r+s) for s in (0,1,2,2,3,3,4,4,5,5))

lam=F(11,4)
I=range(2,9)
def rate(i):
    return F(i+3,2)

A=cost(2*lam)/2
B=cost(lam)+A*weight(5)+sum(weight(i)*cost(lam+rate(i)) for i in I)
C=sum(weight(i)*(cost(rate(i))+sum(weight(j)*cost(rate(i)+rate(j))
                                    for j in I if j>=i)) for i in I)
assert A<F(103,1000) and B<F(631,1000) and C<F(320,1000)
assert 4*A+2*B+C<F(199,100)
print("Mixed upper bounds in millionths",[-(-v*10**6//1) for v in (A,B,C,4*A+2*B+C)])
