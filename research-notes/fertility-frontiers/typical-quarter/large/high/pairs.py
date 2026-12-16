"""Exact checks on rational bands, overlap bounds and primitive-pair grouping."""
from collections import Counter
from fractions import Fraction as R
from itertools import product
from math import comb, gcd, prod

if not __debug__:
    raise SystemExit("Enable assertions")


def budgets():
    a, alpha, rho = map(R, (".161", ".00372", ".03775"))
    A = 1-a*(3+4*rho-5*alpha)
    assert A == R(".4956836")
    savings = [1-a*(3+rho-5*alpha)-R(".5138"), 1-a*(6+4*rho-6*alpha)-R(".013"),
               A-R(".4955"), A-2*a-R(".16"), 1-5*a*(1-alpha)-R(".1979"),
               1-5*a*(1-alpha)-a*(1+5*rho-alpha)-R(".007")]
    assert min(savings)>R(".00008")
    print("rational union margins, units of 1e-8",*(int(t*10**8) for t in savings))
    four = 1-a*(6+rho-5*alpha)
    assert four>R(".03")
    print("four-prime overlap margin",four)
    costs = []
    count = 0
    for shared in range(6):
        assert sum((-1)**s*(s-1)*comb(shared,s) for s in range(2,shared+1))==int(shared>=2)
        if shared<2:
            continue
        for mask in product((0,1), repeat=10):
            count += 1
            omitted = 10-sum(mask)
            common = sum(mask[i]*mask[5+i] for i in range(shared))
            union = 10-omitted-common
            if union<=6:
                cost = a*((10-shared)*(1+alpha)+(shared-common)*rho+common-10-10*alpha)
            else:
                r = min(common,5-shared)
                assert shared in (2,3) and shared+r+omitted>=4
                cost = a*(5*(1+alpha)+5-shared-r+5*rho-omitted-10*alpha)-1
                assert cost+10*a*alpha<0
            costs.append(cost)
    assert max(costs)==-2*a*alpha
    print("overlap masks",count,"minimum relative saving",-max(costs))


def primitive_pairs():
    # Compute the signed determinant histogram in two independent ways.
    den = (2,3,5,7,11)
    q = prod(den)
    for shared in range(6):
        other = prod(den[:shared]+(13,17,19,23,29)[shared:])
        g = gcd(q,other)
        A,B = q//g,other//g
        L = g*A*B
        X = max(7,L//101)
        bound = (L-1)//X
        direct,lift = Counter(),Counter()
        for t in range(q):
            if gcd(t,q)!=1:
                continue
            # Enumerate second numerators in the circular neighborhood.
            for z in range((t*B-bound-1)//A,(t*B+bound)//A+1):
                k = t*B-z*A
                if abs(k)<=bound and gcd(z,other)==1:
                    direct[k]+=1
        for k in range(-bound,bound+1):
            t0 = (k*pow(B,-1,A))%A
            for t in range(t0,q,A):
                z,rem = divmod(t*B-k,A)
                assert rem==0 and (z+k*pow(A,-1,B))%B==0
                if gcd(t,q)==gcd(z,other)==1:
                    lift[k]+=1
        assert direct==lift and max(lift.values(),default=0)<=g
        assert (direct[0]>0)==(shared==5)
        print("shared",shared,"primitive pairs",sum(lift.values()),"max lifts",max(lift.values(),default=0))


def masks():
    # Compare the full CRT product and every mask term pointwise.
    q1,q2 = (3,5,7,11,13),(3,5,7,17,19)
    rows = [(h,(prod(hs)//h)*(i+1)%h) for hs in (q1,q2) for i,h in enumerate(hs)]
    coeff = Counter()
    for mask in product((0,1),repeat=10):
        wanted = {}
        weight = R(1)
        for active,(h,d) in zip(mask,rows):
            if active:
                if wanted.setdefault(h,d)!=d:
                    break
            else:
                weight *= R(-1,h)
        else:
            coeff[tuple(sorted(wanted.items()))]+=weight
    for n in range(250):
        expanded = sum(w for cond,w in coeff.items() if all(n%h==d for h,d in cond))
        ramanujan = prod(R(h*int(n%h==d)-1,h) for h,d in rows)
        assert expanded==ramanujan
    print("two-mask CRT checks",250)


if __name__=="__main__":
    budgets()
    primitive_pairs()
    masks()
