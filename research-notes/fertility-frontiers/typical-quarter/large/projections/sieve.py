"""Exact margins and Fourier regressions for sieve.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, gcd

if not __debug__:
    raise SystemExit('Enable assertions')

a, alpha, cap = Q('0.161'), Q('0.00372'), Q('3.02')/80
for j in (1,2,3):
    assert 2*j*a < 1
    print('active',j,'mean square saving',j*a*alpha)
for j,t in [(4,Q('0.30')),(5,Q('0.16'))]:
    l, s = j*a, j*a*(1+alpha-cap)
    assert t < l
    margin = s-max(2*t,t+2*l-1)
    print('active',j,'numerator exponent',t,'saving before logs',margin)
    assert margin > Q('0.007')

# Check the exact Fourier identity without floating-point roots of unity.
# For squarefree q the sum over reduced t is the Ramanujan sum below.
def ramanujan(factors, m):
    return prod((h if m%h==0 else 0)-1 for h in factors)

def subs(factors):
    for j in range(len(factors)+1):
        yield from combinations(factors,j)

def derivative(labels):
    q = prod(h for h,d in labels)
    return sum(d*(q//h) for h,d in labels)

# Small surrogate labels. A prime may have several distinct residues.
pools = [[(3,1),(3,2)],[(5,4),(17,3)],[(7,2)],[(11,3),(11,5)],[(13,6)]]
rows = list(product(*pools))
total = Q(0)
for row in rows:
    b = prod(h for h,d in row)
    D = derivative(row)
    total += Q(1,b)
    assert gcd(b,D)==1
    for J in subs(range(5)):
        active = tuple(row[i] for i in J)
        q = prod(h for h,d in active)
        assert (D-(b//q)*derivative(active))%q==0
for n in range(400):
    original = sum((n-derivative(r))%prod(h for h,d in r)==0 for r in rows)
    part = total
    for r in rows:
        hs = tuple(h for h,d in r)
        m = n-derivative(r)
        part += Q(sum(ramanujan(J,m) for J in subs(hs) if J),prod(hs))
    assert part==original
print('grouped CRT checks',len(rows),'tuples, 400 integers')

# For the high-moment comparison, the main term budget is j(1-beta).
beta = 5*a
for e,k in [(Q('.05192'),4),(alpha,5)]:
    assert (k-1)*(1-beta)<=beta*(1-e)<k*(1-beta)
    print('label exponent',e,'first even moment passing the test',2*k)
