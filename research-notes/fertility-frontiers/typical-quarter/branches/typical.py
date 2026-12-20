"""Exact certificate for the alphabet with an extra branch and backward padding."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round18"))
from analytic import enclosure, order, SCALE

if not __debug__:
    raise SystemExit("Enable assertions")

sig, u = Q(53,34), Q(27,1000)
tau = {2: Q(797,1000), 3: Q(948,1000)}
z = 1/(1-u)
modes = 12
primes = [p for p in range(2,151) if all(p%i for i in range(2,p))]
orders = {j: [order(j,p) for p in primes] for j in range(2,151)}


def scaled(bounds):
    a, b = (v*SCALE for v in bounds)
    assert a.denominator == b.denominator == 1
    return int(a), int(b)


# Enclose the basic factors separately.
def wt(x):
    return scaled(enclosure(x,sig))


def mult(x,y,up):
    return (x*y + up*(SCALE-1))//SCALE


side = {j: scaled(enclosure(z**2*(z**j-1)/(z-1), sig,
                           tau[2]**r[0]*tau[3]**r[1])) for j,r in orders.items()}
shifts = [wt(z**(s+1)/u) for s in range(301)]
powers = [wt((1+u*u*z)**d) for d in range(modes+1)]


def branch_order(j,t,b,p):
    # [x^i] (1+x)^t A^b B_j(1+x), where i>=1 and A=1+x^2/(1+x).
    for i in range(1,j+t+3):
        x = comb(j+t+2,i+1)-comb(t+2,i+1)
        if b:
            x += comb(j+t+1,i-1)-comb(t+1,i-1)
        if x % p:
            return i-1
    raise ArithmeticError("No leading term")


def donors():
    for j in range(2,71):
        for t in range(39):
            for b in range(2):
                if (not b and t==1) or (b and t==0):
                    continue
                if b and (j==2 and (t+1)%3==0 or j==3 and (t+1)%2==0):
                    continue
                yield j,t,b


def prepare():
    # Aggregate by the increase in the number of available corrections.
    buckets = [[[0]*(len(primes)+1) for _ in range(2)] for _ in range(2)]
    for row in buckets:
        row[0][0] = SCALE
    for j,t,b in donors():
        a = j*(j+2*t+3)//2
        assert 2*a==j*(j+2*t+3) and j+2*t+3<=150
        w = (z**2/(z-1))*(z**t*(1+u*u*z)**b*z**2*(z**j-1)/(z-1)-j)
        v = [branch_order(j,t,b,p) if a%p==0 else 0 for p in primes]
        bounds = scaled(enclosure(w*z**(t+3-b),sig,tau[2]**v[0]*tau[3]**v[1]))
        for rows,W in zip(buckets,bounds):
            row=rows[1-b]
            row[0]+=W
            for k,order_ in enumerate(v,1):
                row[k]+=W*order_
    return buckets


def evaluate(up,branches):
    # Row 0 blocks all positive d. Row i>0 permits 0..i.
    # The first component is total weight. The rest are weighted order sums.
    cols = len(primes)+1
    def empty():
        return [[0]*cols for _ in range(modes+1)]
    tab = empty()
    table = {}
    for j in orders:
        f = [SCALE]
        for _ in range(8):
            f.append(mult(f[-1],side[j][up],up))
        table[j] = f
    for a,x in enumerate(table[2]):
        for b,y in enumerate(table[3]):
            k = 0 if a*b else min(modes,a+b+1)
            w = mult(x,y,up)
            tab[k][0] += w
            tab[k][1] += a*w
            tab[k][2] += 2*b*w
    for j in range(4,151):
        nxt = empty()
        for i,old in enumerate(tab):
            for m,weight in enumerate(table[j]):
                row = nxt[min(modes,i+m) if i else 0]
                row[0] += mult(old[0],weight,up)
                for k,r in enumerate(orders[j],1):
                    row[k] += mult(old[k]+m*r*old[0],weight,up)
        tab = nxt
    nxt = empty()
    for i,old in enumerate(tab):
        for c,add in enumerate(branches[up]):
            row = nxt[min(modes,i+c) if i else 0]
            row[0] += mult(old[0],add[0],up)
            for k in range(1,cols):
                row[k] += mult(old[k],add[0],up)+mult(old[0],add[k],up)
    tab = nxt
    ans = [0]*cols
    total = 0
    for d in range(modes+1):
        sw = sum(shifts[s][up] for s in range(d,301) if d or s!=1)
        total += mult(sw,powers[d][up],up)
        for k,x in enumerate(tab[d]):
            ans[k] += mult(total,x,up)
    return ans


if __name__=='__main__':
    print("Donor types",sum(1 for _ in donors()))
    branches = prepare()
    lo,hi = evaluate(0,branches),evaluate(1,branches)
    assert all(0<=x<=y for x,y in zip(lo,hi))
    print("sigma",sig,"Z bounds in trillionths",lo[0],hi[0])
    means = {p:(a*10**6+lo[0]-1)//lo[0] for p,a in zip(primes,hi[1:])}
    print("Largest order bounds in millionths",sorted(means.items(),key=lambda x:-x[1])[:5])
    assert max(means.values()) < 999000
    a,b = (x*1000//hi[0] for x in lo[1:3])
    print("Thousandth lower bounds at 2,3",a,b)
    ratio = Q(lo[0],SCALE)**1000 / (tau[2]**a*tau[3]**b)
    assert ratio > 1
    print("Entropy ratio lower bound in thousandths",int(ratio*1000))
    assert all(sum(s*shifts[s][0] for s in range(d,301) if d or s!=1)>
               3*sum(shifts[s][1] for s in range(d,301) if d or s!=1)
               for d in range(modes+1))
    print("All conditional shift means exceed three")
