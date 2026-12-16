"""Finite sanity checks for the typical-quarter drafts. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions")


def budget():
    # D_m / k^4 lower bound from the dispersion sum, increasing with k.
    k, a = 1026, F(16, 5)
    m = F(k-1, 2)
    lower = (1-F(1,k))**4 * (1-2/m) * (1-1/m**2) / 48
    assert 1/(8*lower) < F(605,100)
    assert a/2 < F(605,100)/a
    # (k/(k+1))^(3/2) * (k-1)/(k-2) < 1 iff this is positive.
    # (k+1)^3 (k-2)^2 - k^3 (k-1)^2
    for j in range(1026, 1050):
        assert (j+1)**3*(j-2)**2-j**3*(j-1)**2 == j**4-6*j**3+j**2+8*j+4
    b,r = F(902,1000), F(98,10**6)
    s=F(799,10000)
    slack=F(1,10**5)
    assert F(40,57)+2*a/32+slack < b
    assert a/32**3 < r
    assert 1-F(40,57)-(a+F(121,10)/a)/32-slack > s
    # Charge cardinality and count budgets directly before rounding b.
    k=1025
    print("order, ceil(1000 * count budget), ceil(1000 * degree budget)")
    while k>2:
        d=(k-1)//2
        q=k-d
        v=max(r*F(k-2*d+1,k-2*d),(b+k*r)/(q+1))
        assert k>=2*d+1 and v>r
        k,b,r=q,b+d*v,v
        print(k,-(-1000*b//1),-(-1000*r//1))
    A,Y=2677,5356
    c=F(37,10**7)
    assert r<b<A and 2*A+2*s<Y
    assert 4*c<F(1485,10**8)<s/Y
    print("margin above c =",s/(4*Y)-c)


def moments(P, k):
    return tuple(sum(x*j**i for j,x in P.items()) for i in range(k+1))


def normalized(P,k):
    b,D=moments(P,1)
    return moments({j-D//b:x for j,x in P.items()},k)


def lift(P,s):
    # Ordinary lift in z, no use of the moment projection identity.
    ans=Counter()
    for j,x in P.items():
        for i in range(2,j+s+2):
            ans[i]+=x
    return ans


def recovery():
    k=5
    seen={}
    exact={}
    cases=0
    for coeff in product(range(4),repeat=4):
        P={i+2:x for i,x in enumerate(coeff) if x}
        if len(P)<2:
            continue
        b,D=moments(P,1)
        X=normalized(P,k)
        for S in range(10,36):
            Q=lift(P,S-D//b)
            out=normalized(Q,k-1)
            record=moments(Q,k-1)
            assert record[0]==b*S+D%b
            line=tuple(X[i]-b*(-S)**i for i in range(1,k+1))
            assert exact.setdefault((S,line),record)==record
            assert exact.setdefault(('reverse',S,record),line)==line
            assert seen.setdefault(out,(S,record))==(S,record)
            cases+=1
    print("finite lift comparisons:",cases,"distinct normalized outputs:",len(seen))
    # A genuine ambiguity at normalized order one.
    low={}
    for S,record in seen.values():
        key=(record[0],record[1]%record[0])
        if low.setdefault(key,S)!=S:
            print("order-one ambiguity: count, residue, two shifts =",*key,low[key],S)
            break
    else:
        raise AssertionError("missing negative control")


def crt():
    pool=(11,13,17,19)
    aux=(23,29,31)
    cases=0
    for I,J in product(combinations(pool,2),repeat=2):
        A,B=prod(I),prod(J)
        g=gcd(A,B)
        for q,v in product(aux,repeat=2):
            def classes(I,q):
                A=prod(I)
                return [(q*sum(A//p*x for p,x in zip(I,xs))+
                         A*((q*q+6*q+1)//4))%(A*q)
                        for xs in product(range(1,4),repeat=2)]
            left,right=classes(I,q),classes(J,v)
            assert len(set(left))==len(set(right))==9
            for x,y in product(left,right):
                assert ((x-y)%gcd(q*A,v*B)==0)==(
                    (x-y)%g==0 and (A-B)%gcd(q,v)==0)
                cases+=1
            assert sum((x-y)%g==0 for x,y in product(left,right))<=3**(4-len(set(I)&set(J)))
    print("CRT compatibility checks:",cases)


if __name__=="__main__":
    budget()
    recovery()
    crt()
