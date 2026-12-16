"""A convergent squared-weight sum over all heights. No floating point."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions")

scale = 10**15
x = Q(4,5)
lam = Q(3,4)
D, N = 40, 128
weights = [lam**(2*j-2) for j in range((D+N)//2+1)]
total = Q(0)
for d in range(D):
    for n in range(N):
        if n==1 or d+n//2==0:
            continue
        for j in range((d+n//2)//2+1):
            m = 2*d+n-j
            assert m>=2
            modes = 1 if (2*j==d+n//2 or (n==2 and d==0)) else 2
            upper = Q(isqrt(scale**2//m**7)+1, scale)
            total += x**d*modes*weights[j]*upper

# On the tails m >= 3n/4 and also m >= d.
# Sum first over j, then dominate by a cubic and integrate.
c = 2/lam**2/(1-lam**2)
n_tail = c/(1-x)*Q(4,3)**3/(2*(N-1)**2)
d_tail = c*N*x**D/(1-x)/D**3
print("finite part upper, millionths", int(total*10**6)+1)
print("tail upper, millionths", int((n_tail+d_tail)*10**6)+1)
assert total+n_tail+d_tail < x
# Single small code at h=2 supplies squared activity (4/3)^2 / 2^3.5.
assert (Q(16,9)/Q(3,20))**2 > 2**7
# sigma >= 1.999, thus 1024^(2 sigma-3.5) >= 2^4.98 > 31.
assert 2**249 > 31**50
# Each individual squared activity <= (x-.15)/31 and in fact
# each individual activity <= H^(-sigma+log2(4/3)) < 1/1024.
assert Q(4,3)**2 < 2
t = (x-Q(3,20))/31/(1-Q(1,1024))
assert t < Q(21,1000)
factor = 1+4*t/(1-t)
assert Q(909,1000)*factor < Q(99,100)
print("aggregate repeated-group factor upper", factor)
print("pressure at two upper", Q(909,1000)*factor)
