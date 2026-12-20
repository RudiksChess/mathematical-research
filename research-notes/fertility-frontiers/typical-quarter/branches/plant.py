"""Test product invariants, cancellation and exact asymptotic margins."""
from fractions import Fraction as F
from itertools import product
from math import gcd,prod
from cube import build,donor,STEPS,V,cuts

if not __debug__:
    raise SystemExit("Enable assertions")

A,S,Y,mu=map(F,("2.6616",".35846","5.6819",".000002"))
assert Y/2>A+mu
assert Y>2*A+S+mu and S-mu>F(".063087")*Y
print("relative collision slack",Y-2*A-S-mu,"mass slack",S-mu-F(".063087")*Y)
assert [cuts(w,True,3) for w in V]==[(216,1201,4692,15194),(216,1633,8606,37019)]
assert [cuts(w[:-1],False,0)[0] for w in V]==[5,11]
assert [cuts(w,False,0)[0] for w in V]==[54,132]
def key(x):
    h,d,e=x
    return 2*h*e-d*(d+h)

def join(x,y):
    h,d,e=x
    q,c,f=y
    out=(h*q,d*q+h*c,e*q+d*c+h*f)
    assert key(out)==q*q*key(x)+h*h*key(y)
    return out

_,x,delta=build()
inputs=[donor(x,s) for s in STEPS]
for r in range(1,10):
    b=prod(v[0] for v in inputs[:r])
    seen=set()
    for digits in product((0,1),repeat=r):
        w=(1,0,0)
        for (q,d,e),i in zip(inputs,digits):
            w=join(w,(q,d,e+i*delta))
        for h,d,e in inputs[r:]:
            assert gcd(b,h)==1
            m,c,f=join((h,d,e),w)
            assert gcd(m,key((m,c,f)))==1
            token=m,c%m,key((m,c,f))
            assert token not in seen
            seen.add(token)
    print("digits",r,"recovered records",len(seen))
