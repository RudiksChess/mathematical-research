"""Independent arithmetic and word checks for the 0.0111 argument."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round8"))
from checks import words, count
from tree import weak


def rational_budgets():
    # K = 2^240, so K^(-1/6) = 2^(-40).
    slack = F(1, 100000)
    sigma = F(57,40)
    assert 600*4/sigma/2**120 < slack/2
    assert 200*4/sigma < 600
    assert 600*F(3,2)<1024  # (K-1)/(K-2) < 3/2
    eta=F(1001,1000)
    prod = F(1)
    for k in range(3,1001):
        m=F(k*(k+1),4)
        prod *= 1+eta/m
        if k <= 7:
            # u_{k+1} >= 1. Ignore the helpful additive term at k.
            margin=eta/m*(1+eta/F((k+1)*(k+2),4))-F(k-1,k-2)*eta/F((k+1)*(k+2),4)
            assert margin>2048*F(1,2**40)
    assert prod/(1-4*eta/1001)<F(3495,1000)
    u = F(3495,1000)*(1+3072*F(1,2**40))
    B=1/sigma+slack+u-1
    s=1-1/sigma-2*slack
    assert B<F(32,10)
    assert s>F(298,1000)
    print("direct initial descent, K=2^240, count budget per L below", F(-(-10**6*B//1),10**6))
    print("mass budget per L above", F(s*10**6//1,10**6))
    A,s,Y=F(32,10),F(298,1000),F(67,10)
    print("prime placement margin", Y/2-A)
    print("relative duplicate margin", Y-2*A-s)
    assert Y-2*A-s>0 and Y-2*A-2*s<0
    assert 4*F(111,10000)<F(4445,100000)<s/Y


def small_words():
    # Check actual words under both maps. Distinct exact words with the
    # same order-two data modulo translation are counted only once.
    raw=0
    classes={}
    for n in range(1,8):
        for w in words(n):
            b=count(w,True)
            if b<=1 or not count(w,False):
                continue
            D=weak(w,1)
            if gcd(b,D)!=1:
                continue
            N=2*b*weak(w,2)-D*(b+D)
            assert N>0 and gcd(b,N)==1
            classes.setdefault((b,D%b,N),w)
            raw+=1
    print("unit words through length seven",raw,"normalized classes",len(classes))
    seen={}
    hits=0
    for key,w in classes.items():
        b,_,N=key
        D=weak(w,1)
        for s in range(2,12):
            y=w
            for r in [2]*(s%2)+[1]*((s-3*(s%2))//2):
                y=tuple(i+1 for i in y)+(1,)*r+(max(y)+2,)
            v=y+(max(y)+1,)
            p=b*s+D
            assert count(y,False)>0 and count(y,True)==b
            assert count(v,True)==p and count(v,False)>0
            Dplus=weak(v,1)
            assert 2*b*Dplus==p*p+3*b*p+N
            if gcd(p,2*N)==1:
                assert gcd(p,Dplus)==1
            else:
                continue
            if any(p%i==0 for i in range(2,isqrt(p)+1)):
                continue
            assert Dplus%p==weak(y,2)%p!=0
            seen.setdefault((p,Dplus%p),[]).append(key)
            hits+=1
        # The computed values are already saved, discard the expensive suffixes.
        weak.cache_clear()
        count.cache_clear()
    collisions=0
    for (p,r),rows in seen.items():
        for (b,d,N),(c,e,U) in combinations(rows,2):
            det=c*N-b*U
            assert det!=0 and det%p==0
            if not collisions:
                print("common prime and residue",p,r,"parent data",(b,d,N),(c,e,U),"determinant",det)
            collisions+=1
    print("prime hits",hits,"distinct offsets",len(seen),"colliding pairs",collisions)
    assert collisions>0


if __name__=="__main__":
    rational_budgets()
    small_words()
