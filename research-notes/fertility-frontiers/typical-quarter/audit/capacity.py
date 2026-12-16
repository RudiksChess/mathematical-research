"""Rational majorant for the full spare catalogue at exponent 11/4."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions")

x, a = Q(3,2), Q(3,20)
assert 2**11*a**4 >= 1
assert Q(2,3)**11 < Q(1,3)**4
D, N = 24, 4096
scale = 10**15

def upper(m2):
    # majorize (m2/2)^(-11/4) by taking upper fourth roots
    return isqrt(isqrt(scale**4*2**11//m2**11))+1

# For fixed d,n, increase j by one to move two indices to the left.
powers = [0]*4+[upper(i) for i in range(4,5*D+2*N+1)]
prefix = powers.copy()
for i in range(2,len(prefix)):
    prefix[i]+=prefix[i-2]
total, mass = Q(0), Q(1)
for d in range(D):
    charge = 0
    for n in range(N):
        if n==1 or (n==0 and d==0):
            continue
        j=(d+n//2)//2
        top=5*d+2*n
        low=top-2*j
        assert low>=4
        charge+=4*(prefix[top]-prefix[low-2])
        if 2*j==d+n//2 or (d==0 and n==2):
            charge-=powers[low]
    total+=mass*Q(charge,3*scale)
    mass*= (x+d*a)/(d+1)

# m >= 3n/4, with <= 1 + d/2 + n/4 choices of j.
assert Q(4,3)**11 < Q(9,4)**4
# sum M_d = (1-a)^(-x/a), sum d M_d = x/(1-a) sum M_d.
s0 = (1-a)**(-10)
s1 = x*s0/(1-a)
# (N-1)^(-3/4) < 1/500.
assert (N-1)**3 > 500**4
ntail=3*((s0+s1/2)*Q(4,7*(N-1)*500)+s0*Q(1,3*500))
# d>=24, every ratio <=1/4, m>=2 and hence m^(-11/4) <=1.
assert (x+D*a)/(D+1)<=Q(1,4)
dtail=Q(4,3)*N*mass*((1+D//2+N//4)*Q(4,3)+Q(2,9))
def ceil6(t):
    return -(-10**6*t//1)
print("finite contribution, upper millionths",ceil6(total))
print("padding tail, upper millionths",ceil6(ntail))
print("arity tail, upper millionths",ceil6(dtail))
print("full majorant, upper millionths",ceil6(total+ntail+dtail))
assert total+ntail+dtail<x
assert Q(4,7)*Q(7,4)==1
print("threshold for prefix count",Q(4,7))
