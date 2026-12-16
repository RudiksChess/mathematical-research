"""Exact rational certificate for the finite patterns in patterns.md."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache

if not __debug__:
    raise SystemExit("Enable assertions")

X = Q(3,4)
lam = Q(3,4)
S = 10**13
N, D, J = 4096, 40, 52
assert 5**7 * 100**4 < 9**7 * 36**4  # (5/9)^(7/4)<.36

def up(q):
    return (q.numerator+q.denominator-1)//q.denominator

@lru_cache(None)
def charge(m2):
    return 1 + isqrt(isqrt((S**4 * 2**7)//m2**7))

weights = [up(S*lam**(j-1)) for j in range(J)]
# All j>=J, both modes, even before imposing feasibility.
extra = up(S**2 * 136*lam**(J-1)/(1-lam))
total = Q(0)
for d in range(D):
    ss = 0
    for n in range(N):
        if n==1 or d+n//2==0:
            continue
        t = extra
        slots = d+n//2
        for j in range(min(J,slots//2+1)):
            m2 = 5*d+2*(n-j)
            cost = charge(m2)
            if 2*j < slots and (d>0 or n!=2):
                assert m2>=5
                cost += charge(3*(m2-2))
            t += 100*weights[j]*cost
        ss += t*t
    total += X**d * ss / (100*S*S)**2

C = Q(136,100)/lam/(1-lam)
assert (Q(4,3)**7 < 2**4)
tail_n = (C*2*Q(4,3))**2 / (1-X) / isqrt((N-1)**3)
tail_d = N*C**2*X**D / (1-X) / (3*D//2)**3
for label,q in [('finite',total),('padding tail',tail_n),('arity tail',tail_d)]:
    print(label,'upper in millionths',up(10**6*q))
assert total+tail_n+tail_d < X
assert Q(16,9)**2 > Q(15,100)**2 * 2**7
assert 2**249 > 31**50
square = (X-Q(15,100))/31
assert square < Q(14,100)**2
t = square/(1-Q(14,100))
pressure = Q(909,1000)*(1+4*t/(1-t))
print('pressure upper',pressure)
assert pressure < Q(994,1000)
