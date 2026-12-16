"""Exact checks for random translated moment coordinates and entropy budgets."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions")


def budgets():
    k = 130
    # m >= (k-2)/4 and m^2 (k-2m) increases on [0,k/3].
    h = Q(2, k)
    C = Q(204, 100)
    assert 2 / ((1-h)**2*(1+h)) < C
    a = Q(7, 2)
    d = a - C/a
    root = Q(1135,100)
    b, r = Q(13185,10000), Q(2394,10**6)
    s = Q(1336,10000)
    assert root**2 < 129
    assert d > 0 and a > 3
    assert Q(40,57) + 2*a/root < b
    assert a/root**3 < r
    assert a-C/a*(1+2*d/root)**2 > 0
    mass = 1-Q(40,57) - C/a*(2/root+4*d/root**2+8*d*d/(3*root**3))
    assert s < mass
    print("mass margin", mass-s)
    k = 129
    print("order, ceilings of 1000000 times log count and log degree budgets")
    while k>2:
        n = (k-1)//2
        q = k-n
        v = max(r*Q(k-2*n+1,k-2*n), (b+k*r)/(q+1))
        assert v > r
        k,b,r = q,b+n*v,v
        print(k, -(-10**6*b//1), -(-10**6*r//1))
    A = Q(2377,10)
    Y = 476
    eta = Q(2805,10**7)
    c = Q(7,10**5)
    assert r < b < A and 2*A+2*s < Y
    assert 4*c < eta < s/Y
    print("dyadic exponent", eta, "row coefficient", c)
    print("row margin", eta/4-c)


def law(p, J):
    N = p**J
    poles = [(a,b) for a,b in product(range(N),repeat=2) if (a-b)%p]
    total=0
    for w in range(1,J):
        triples=Counter()
        for a,b in poles:
            residues=Counter()
            for s in range(N):
                if (b-s)%p**w==0 and (b-s)%p**(w+1):
                    assert (a-s)%p
                    t=((b-s)//p**w*pow(a-s,-1,p**(J-w)))%p**(J-w)
                    residues[t]+=1
                    triples[s]+=1
                    total+=1
            assert residues == {i:1 for i in range(p**(J-w)) if i%p}
        # Joint uniform triples also arise by choosing s first.
        assert len(triples)==N and len(set(triples.values()))==1
    print("admissible (pole, pole, shift, valuation) quadruples",p,J,total)


def coeffs(k,i,a,b):
    return tuple(sum(comb(k-i,r)*a**(k-i-r)*comb(i,j-r)*b**(i-j+r)
                     for r in range(max(0,j-i),min(k-i,j)+1))
                 for j in range(k+1))


def algebra():
    checks=0
    for k in range(2,15):
        g=[int(i>k/2) if 2*i!=k else Q(1,2) for i in range(k+1)]
        u=[2+(3*i**2+k)%27 for i in range(k+1)]
        assert all(g[k-i]+g[i]==1 for i in range(k+1))
        assert (sum(u)*sum(i*g[i]*x for i,x in enumerate(u))
                -sum(i*x for i,x in enumerate(u))*sum(a*x for a,x in zip(g,u))
                ==sum((j-i)*(g[j]-g[i])*u[i]*u[j]
                       for i in range(k+1) for j in range(i+1,k+1)))
        m=(k+1)//4
        # Coupling nearest endpoints of the two pairs i,j gives this
        # distance: left endpoint 2j+1, right endpoint k-2i-1.
        assert sum(k-2*i-1-(2*j+1) for i in range(m) for j in range(m))==m*m*(k-2*m)
        for a,b in [(2,5),(4,3),(1,9)]:
            for i in range(k+1):
                c=coeffs(k,i,a,b)
                assert c==coeffs(k,k-i,b,a)
                for s in range(12):
                    assert sum(t*(-s)**j for j,t in enumerate(c))==(a-s)**(k-i)*(b-s)**i
                    checks+=1
    print("moment direction evaluations",checks)


if __name__=="__main__":
    budgets()
    law(3,3)
    law(5,2)
    algebra()


def stronger():
    eta=Q(1001,1000)
    A,Y,s=Q(419,100),Q(87,10),Q(298,1000)
    product_bound=Q(1)
    for k in range(3,1001):
        m=k*k//4
        assert m==sum(range(k-1,0,-2))
        assert (k+1)**2//4*(k-2) >= (k-1)*m
        product_bound*=1+eta/m
    product_bound/=1-4*eta/999
    assert product_bound<Q(447,100)
    assert Q(40,57)+product_bound-1<A
    assert 1-Q(40,57)>s
    alpha,c=Q(341,10000),Q(85,10000)
    assert Y > 2*A+s and s/Y>alpha>4*c
    print("upper product rounded up to millionths", -(-10**6*product_bound//1))
    print("new exponent",alpha,"new row coefficient",c)


def filtration():
    p,J=3,4
    N=p**J
    # All digits known at J. Try both clustered and scattered success events.
    for subset in [set(range(21)),{0},set(range(0,N,p)),{r for r in range(N) if r*r%23<9}]:
        for zeta in [Q(1,20),Q(2,5),Q(3,4)]:
            good=set(range(N))
            for w in range(1,J):
                for B in range(N):
                    cell=[r for r in range(N) if (r-B)%p**w==0]
                    ring=[r for r in cell if (r-B)%p**(w+1)]
                    mass=Q(sum(r in subset for r in cell),len(cell))
                    ring_mass=Q(sum(r in subset for r in ring),len(ring))
                    assert abs(mass-ring_mass)<=Q(1,p)
                    if mass<zeta:
                        good.discard(B)
            assert len(subset-good)<=N*zeta
    print("prefix filtration and shell estimates passed")


if __name__=="__main__":
    stronger()
    filtration()


def all_pairs():
    eta = Q(1001,1000)
    bound = Q(1)
    for k in range(3,1001):
        m=Q(k*(k+1),4)
        assert 2*m-k >= k
        assert (Q((k+1)*(k+2),4)+eta)/m > Q(k-1,k-2)
        bound*=1+eta/m
    bound/=1-4*eta/1001
    assert bound<Q(3495,1000)
    A,s,Y=Q(32,10),Q(298,1000),Q(67,10)
    assert Q(40,57)+bound-1 < A
    assert 1-Q(40,57)>s and 2*A+s<Y
    alpha,c=Q(4445,10**5),Q(111,10**4)
    assert 4*c < alpha < s/Y
    print("all pairs product rounded up to millionths",-(-10**6*bound//1))
    print("all pairs exponent",alpha,"row coefficient",c)
    tests=0
    for p in (5,7,11):
        for n in range(1,p):
            for m in (p,p*p,p**3):
                counts=Counter(pow(t,n,m) for t in range(m) if t%p)
                assert max(counts.values())<=n
                tests+=1
    print("unit power-map multiplicity checks",tests)


if __name__=="__main__":
    all_pairs()
