"""Try to break the backward padding decoder and verify some actual prefixes."""
from math import comb,gcd
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import sys

from typical import branch_order, donors, primes
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"frontiers"))
from wordcheck import seed, base, polynomial, check, tight, word, fresh, above

if not __debug__:
    raise SystemExit("Enable assertions")


def multiply(g,q):
    v=[0]*(len(g)+len(q)-1)
    for i,x in enumerate(g):
        for j,y in enumerate(q):
            v[i+j]+=x*y
    return v


def decode(v):
    # Strip the monomial from the product PD.
    v=v[4:]
    assert v[0]>0 and v[1]==2*v[0]
    i=next(i for i,x in enumerate(v) if x!=(i+1)*v[0])
    delta=(i+1)*v[0]-v[i]
    j,r=divmod(v[0],delta)
    assert not r
    b=3-((i+2)*v[0]-v[i+1])//delta
    return j,i-2+b,b


def letters():
    direct=0
    orders=0
    plus=set()
    for j,t,b in donors():
        q=polynomial([0,0]+[1]*j,(),b,t)
        assert sum(q)==j*(j+2*t+3)//2 and q[-1]==1
        pad=t+3-b
        p=polynomial(base,(),1,1+pad)
        v=multiply(p,q)
        assert decode(v)==(j,t,b)
        plus.add((j,t,b))
        # Compute modular orders independently from the output coefficients.
        for prime in primes:
            i=0
            while sum(x*comb(k,i) for k,x in enumerate(q) if k>=i)%prime==0:
                i+=1
            assert i==branch_order(j,t,b,prime)
            orders+=1
        if (j<=6 and t<=6) or (j==70 and t==38):
            w=tight(j)
            w=word(w+fresh(w),(),b,t)
            check(w,q)
            a=above(word(seed,(),1,1+pad),w)
            # Use the unmatched join for a doubled donor, matched otherwise.
            r=1 if b else 2
            a=a+(w if b else w[-1:]+w)+fresh(a)*r
            check(word(a,(),1,1),polynomial(v,(),r,r))
            direct+=1
    print("Decoded",len(plus),"branches, modular order checks",orders,"joined words",direct)
    # The excluded indices really can introduce a root of unity.
    for j,t,r in [(2,2,3),(3,1,2)]:
        q=polynomial([0,0]+[1]*j,(),1,t)
        assert len(set(sum(q[k::r]) for k in range(r)))==1
    print("Excluded roots reproduced")


def residue(g):
    return sum(g),sum(i*x for i,x in enumerate(g))


def balanced():
    # Direct symbolic checks on the first 100 ordered pairs from a small pool.
    pool=[polynomial(base,(),0,s) for s in range(2,96)]
    pool=[g for g in pool if gcd(*residue(g))==1][:10]
    assert len(pool)==10
    for p in pool:
        for q in pool:
            B=max(sum(p),sum(q)).bit_length()
            E=max(len(p),len(q))
            M=(B+2)*(E+128)
            def choose(g,offset,avoid):
                b,D=residue(g)
                N=b*sum(i*i*x for i,x in enumerate(g))-D*D
                s=next(i for i in range(M+offset,M+offset+64)
                       if gcd(i*b+D,2*N*avoid)==1)
                assert s>B*(E+128)
                f=polynomial(g,(),0,s)
                h,d=residue(f)
                assert h==s*b+D and gcd(h,d)==1
                return h,d
            h,d=choose(p,0,1)
            a,b=choose(q,64,h)
            assert gcd(h*a,d*a+b*h)==1
    print("Coprime branch pairs",len(pool)**2)


if __name__=='__main__':
    letters()
    balanced()
