"""Finite certificates for the higher-order branch note. Python 3.9+, no dependencies."""
from itertools import combinations
from math import gcd, comb, factorial
from fractions import Fraction as F
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions required")


def values(p):
    for x in range(1,p):
        if gcd(x,p)!=1:
            continue
        y=pow(x,-1,p)
        yield (x,(x*x+2-3*y*y)*pow(48,-1,p)%p,(x-2*y+y**3)%p,
               (x*x+3*y*y)%p,(x+2*y-3*y**3)%p)


def extend(A, vals, p):
    """Bit i at (h,v) records the third invariant i."""
    mask=(1<<p)-1
    B={}
    for (h,r),m in A.items():
        for x,v,t,_,_ in vals:
            key=h*x%p,(r+v)%p
            shifted=((m<<t)&mask)|(m>>(p-t))
            B[key]=B.get(key,0)|shifted
    return B


def regular(p):
    vals=list(values(p))
    A={}
    for (x,v,t,a,b),(y,u,j,c,d),(z,w,k,e,f) in combinations(vals,3):
        if ((a-e)*(d-f)-(b-f)*(c-e))%p:
            key=(x*y*z%p,(v+u+w)%p)
            A[key]=A.get(key,0)|1<<((t+j+k)%p)
    for n in range(3,17):
        yield n,A
        A=extend(A,vals,p)


def masks(A,p,r):
    return {sum(1<<j for j in range(r+1) if (A.get((h,(v-2*j)%p),0)>>w)&1)
            for h in range(1,p) for v in range(p) for w in range(p)}


def small():
    pools={}
    for p in [5,7,11,13,17,19,23]:
        for r,A in regular(p):
            missing=(p-1)*p*p-sum(bin(b).count("1") for b in A.values())
            if r in (9,10,12,16):
                print("prime",p,"r",r,"missing regular triples",missing)
                if p in (5,7):
                    pools[p,r]=masks(A,p,r)
                else:
                    assert not missing
                    break
    for r,c in ((9,9),(10,2),(12,1),(16,0)):
        shared=[a&b for a in pools[5,r] for b in pools[7,r]]
        assert all(w & ((1<<(c+1))-1) for w in shared)
        worst=max((w & -w).bit_length()-1 for w in shared)
        print("r",r,"maximum first common correction",worst)
        assert worst==c


def medium(p):
    vals=[None]+list(values(p))
    inv=[0]+[pow(x,-1,p) for x in range(1,p)]
    good=bytearray(p*p)
    for x,v,t,a,b in vals[1:7]:
        for y,u,l,c,d in vals[1:]:
            ih=inv[x*y%p]
            for z,w,k,e,f in vals[1:]:
                if ((a-e)*(d-f)-(b-f)*(c-e))%p:
                    _,vv,tt,_,_=vals[ih*inv[z]%p]
                    good[((v+u+w+vv)%p)*p+(t+l+k+tt)%p]=1
    return sum(good)


def bridge():
    primes=[p for p in range(29,400) if all(p%d for d in range(2,p))]
    fractions=[(F(medium(p),p*p),p) for p in primes]
    assert min(fractions)[0]>F(1,2)
    print("regular product-one quadruples: primes",len(primes),"minimum fraction",min(fractions))
    assert F(399,400)**8 > F(98,100)
    assert 5**5*F(205,100)/8000 < F(81,100)
    assert 2*5**9*10**3 < 400**4


def ghost(c,m):
    """Coefficients of x F'(x) / F(x) from series coefficients in x=z-1."""
    w=[0]
    for j in range(1,len(c)):
        w.append(((j*c[j]-sum(c[j-i]*w[i] for i in range(1,j)))*pow(c[0],-1,m))%m)
    return w


def core(q,k):
    a=(q-1)//2
    return [comb(a,j+1)+comb(a+1,j+1) for j in range(k+1)]


def raw_invariants(q,m):
    # Reconstruct by binomial sums of weak cut coefficients and t=-log(1-u).
    a=(q-1)//2
    exps=list(range(2,a+2))+list(range(2,a+3))
    h,d,e,f=(sum(comb(i+j-1,j) for i in exps) for j in range(4))
    assert h==q
    b=d*pow(h,-1,m)%m
    c=(e*pow(h,-1,m)-b*pow(2,-1,m))%m
    g=(f-e)*pow(h,-1,m)+b*pow(6,-1,m)
    return q%m,(2*c-b*b)%m,(192*(g-b*c+b**3*pow(3,-1,m)))%m


def lower():
    for m,targets in [(25,{15:(3,20,10),11:(12,10,5),9:(2,4,5),8:(1,1,2)}),
                      (49,{9:(3,1,7),8:(5,6,7)})]:
        A={(1,0):1}
        vals=list(values(m))
        # independent tuple-based recurrence with coefficients from raw cuts
        alt=[raw_invariants(x+2*m if x%2 else x+m,m) for x,_,_,_,_ in vals]
        assert alt==[v[:3] for v in vals]
        B={(1,0,0)}
        for r in range(1,max(targets)+1):
            A=extend(A,vals,m)
            B={(h*x%m,(v+u)%m,(s+t)%m) for h,v,s in B for x,u,t in alt}
            if r in targets:
                h,v,s=targets[r]
                assert len(B)==sum(bin(b).count("1") for b in A.values())
                assert all((A.get((x,u),0)>>t)&1 for x,u,t in B)
                choices=[j for j in range(r+1) if (h,(v-2*j)%m,s) in B]
                print("r",r,"mod",m,"target",targets[r],"corrections",choices)
                expect={(25,15):list(range(1,16)),(25,11):[2,4,5,7,9,10,11],
                        (25,9):[4,9],(25,8):[4],(49,9):[0,1,2,3,5,6,7,8,9],
                        (49,8):[0,1,2,5,6,7,8]}
                assert choices==expect[m,r]


def relations(c):
    w=ghost(c,25)
    phi=(pow(c[0],4,25)-1)//5
    assert (w[5]-w[1])%5==0
    return ((w[4]-phi-4*w[2]-3*w[3])%5,
            ((w[5]-w[1])//5-2*w[1]-4*w[2]-4*w[3]-2*w[4])%5)


def det(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in A[1:]])
               for i,x in enumerate(A[0]))


def higher():
    assert relations([1,1,0,0,0,0])==(0,0)
    assert relations([1,0,1,-1,1,-1])==(3,0)
    assert relations([1,0,0,0,0,1])==(0,1)
    assert relations([1,0,0,0,1,0])[0]==4
    for q in range(1,250,2):
        if q%5:
            assert relations(core(q,5))==(0,0)
    print("Both relations verified on all 100 unit classes mod 125, padding and K tested")
    for p,qs in [(5,(3,7,9,11)),(7,(3,5,9,13))]:
        mat=[]
        for q in qs:
            w=ghost(core(q,4),p*p)
            h=(q**(p-1)-1)//p
            a,b,c=[(w[i]-(-1)**(i-1)*w[1])%(p*p) for i in range(2,5)]
            if p==5:
                h=(h-13*5*h*h)%25
                assert (c-h-4*a-3*b)%5==0
                c=(c-h-4*a-3*b)//5
            mat.append([x%p for x in (h,a,b,c)])
        print("p",p,"matrix",mat,"det mod p",det(mat)%p)
        assert det(mat)%p


def words():
    from local_branching import donor, above, series, count, cut, fresh, join, tight
    # u=x/(1+x). For i>=1, [x^i] u^j=(-1)^(i-j) binom(i-1,j-1) for j>=1.
    def check(w,j):
        G=series(w,6)
        assert G[0]%5 and count(w,False)>0 and max(Counter(w).values())<=2
        c=[G[0]]+[sum((-1)**(i-t)*comb(i-1,t-1)*G[t] for t in range(1,i+1))
                  for i in range(1,6)]
        assert relations(c)==(3*j%5,0)
        count.cache_clear()
        cut.cache_clear()
        return G
    n=0
    for q in range(9,36,2):
        if q%5==0:continue
        w=above(donor(q),(0,))
        G=check(w,0)
        assert G[0]==q
        assert series(w,4)[0]==q
        H=check(join(w,(0,0)),0)
        J=check(w[-1:]+w+(0,)+fresh(w)*2,1)
        assert H[0]==J[0]==q and H[1]==J[1] and H[2]+q==J[2]
        n+=3
    for b in range(4):
        z=()
        for i,q in enumerate((9,11,13)):
            w=above(donor(q),(0,))
            w=w[-1:]+w+(0,)+fresh(w)*2 if i<b else join(w,(0,0))
            z=join(z,w) if z else w
        G=check(join(z,tight(3)),b)
        assert G[0]==9*11*13
        n+=1
    print("Direct weak-cut checks through order five, positive under both maps:",n)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--words',action='store_true')
    args=parser.parse_args()
    higher()
    small()
    lower()
    bridge()
    if args.words:
        words()
