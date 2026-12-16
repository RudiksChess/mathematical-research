"""Split off the unique count-two code and bound the catalogue at 8/3."""
from fractions import Fraction as Q
if not __debug__:
    raise SystemExit("Enable assertions")

x, a = Q(3,2), Q(79,500)
y, c = Q(1343,1000), Q(1,18)
assert (x-y)**3 < Q(1,2**8) < a**3
assert Q(1,3**8) < c**3
assert Q(5,9)**8 < Q(21,100)**3
D, N = 24, 16385
scale = 10**14


def upper(i):
    """Ceiling majorant for scale * (i/10)^(-8/3)."""
    A = scale**3*10**8
    B = i**8
    m = int(scale*(i/10)**(-8/3))
    while m**3*B < A:
        m += 1
    while (m-1)**3*B >= A:
        m -= 1
    assert (m-1)**3*B < A <= m**3*B
    return m


# For fixed d,q,n increasing j decreases 10m by ten.
powers = [0]*20 + [upper(i) for i in range(20,28*D+10*N+1)]
prefix = powers.copy()
for i in range(10,len(prefix)):
    prefix[i] += prefix[i-10]
rest = [Q(1)]
for k in range(D):
    rest.append(rest[-1]*(y+k*c)/(k+1))

total, mass = Q(0), Q(1)
for d in range(D):
    modes = 121 if d else 116
    for q in range(d+1):
        charge = 0
        for n in range(N):
            if n==1 or (n==0 and d==0):
                continue
            j=(d+n//2)//2
            top=28*(d-q)+25*q+10*n
            low=top-10*j
            assert low>=20
            if d:
                assert low>=25
            elif n!=2:
                assert low>=30
            charge+=modes*(prefix[top]-prefix[low-10])
            if 2*j==d+n//2 or (d==0 and n==2):
                charge-=(modes-100)*powers[low]
        total+=a**q*rest[d-q]*Q(charge,100*scale)
    mass*=(x+d*a)/(d+1)

# For both tails use the unsplit multiset series (1-at)^(-x/a).
assert x/a<10 and (N-1)**2>=640**3
assert Q(121,100)**3*Q(4,3)**8<3**3
s0=(1-a)**(-10)
s1=x*s0/(1-a)
ntail=Q(3,640)*((s0+s1/2)*Q(3,5*(N-1))+s0*Q(3,8))
assert (x+D*a)/(D+1)<=Q(1,4)
dtail=Q(121,100)*N*mass*((1+Q(D,2)+Q(N,4))*Q(4,3)+Q(2,9))
def ceil6(t):
    return -(-10**6*t//1)
print("finite contribution, upper millionths",ceil6(total))
print("padding tail, upper millionths",ceil6(ntail))
print("arity tail, upper millionths",ceil6(dtail))
print("full majorant, upper millionths",ceil6(total+ntail+dtail))
assert total+ntail+dtail<x
assert Q(3,5)*Q(5,3)==1
print("threshold for prefix count",Q(3,5))
