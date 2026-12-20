"""Finite checks for local-branching.md. Only the standard library is required."""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
                       "research-notes/fertility-frontiers/typical-quarter/frontiers"))
from wordcheck import above, count, cut, fresh, series, tight

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def join(w, v):
    w = above(w, v)
    return w+v+fresh(w)


def donor(q):
    assert q >= 9 and q % 2
    w = join((0, 1), tight((q-5)//2))
    return w+fresh(w)


def derivative(q):
    assert q % 2
    return (q*q+6*q+1)//4


def var(q, m):
    return (q*q+2-3*pow(q, -2, m))*pow(48, -1, m) % m


def coordinates(q, k):
    """Explicit polynomial in z as a sum of monomials, then formal log."""
    h = (q+1)//2
    exps = list(range(2, h+1))+list(range(2, h+2))
    assert len(exps) == q
    cuts = tuple(sum(comb(a+i-1, i) for a in exps) for i in range(k+1))
    g = [F(sum(a**j for a in exps), q*factorial(j)) for j in range(k+1)]
    f = [F(0)]
    for j in range(1, k+1):
        f.append(g[j]-sum((i*f[i]*g[j-i] for i in range(1, j)), F(0))/j)
    assert q*f[1] == cuts[1] == derivative(q)
    assert 2*f[2] == F(q**4+2*q*q-3, 48*q*q)
    return cuts, f


def exact():
    for q in range(9, 32, 2):
        w = donor(q)
        c, f = coordinates(q, 6)
        assert count(w, False) == q and series(w, 7) == c
        assert gcd(c[1], q) == 1
        count.cache_clear()
        cut.cache_clear()
    print("Direct inverse recursion: 12 donors, orders 0 through 6")
    # The coefficients of q^j f_j are polynomials of degree <=2j.
    # Extrapolate their constants from positive odd arguments.
    for j in range(2, 9):
        grid = list(range(9, 9+2*(2*j+1), 2))
        c = sum(q**j*coordinates(q, j)[1][j]*
                prod(F(-s, q-s) for s in grid if s != q) for q in grid)
        assert c == F((-1)**(j-1), j*4**j)
    print("Pole coefficients by exact interpolation: orders 2 through 8")
    w = join(donor(9), donor(11))
    h, d, e = series(w, 3)
    assert h == 99 and d == 11*derivative(9)+9*derivative(11)
    assert F(2*h*e-d*(d+h), h*h) == sum(2*coordinates(q, 2)[1][2] for q in (9,11))
    s = next(i for i in range(2, 100) if prime(d+i*h))
    u = join(w, tight(s))
    p = d+s*h
    H, D, E = series(u, 3)
    assert (H, D, E) == (h, p, e+s*d+s*(s+1)//2*h)
    assert E % p == (2*h*e-d*(d+h))*pow(2*h, -1, p) % p != 0
    assert max(Counter(u).values()) <= 2 and count(u, False)
    assert series(u+fresh(u), 2) == (p, p+E)
    print("Joined and padded word: length", len(u), "h", h, "p", p, "offset", E % p)
    count.cache_clear()
    cut.cache_clear()


def elementary():
    # Rank two holds once two logarithmic derivatives differ.
    for p in (5, 7, 11, 13):
        steps = [(q, var(q,p), (q*q+3*pow(q,-2,p)) % p) for q in range(1,p)]
        states = set(steps)
        for _ in range(10):
            states = {(h*q % p, (v+w) % p, a if a==b else -1)
                      for h,v,a in states for q,w,b in steps}
        full = sum(a == -1 for _,_,a in states)
        assert full == p*(p-1)
        print("11 donors, prime",p,"full-rank targets",full)
    # Modulo 25 the missing product-one variance ten is a real obstruction.
    pairs = {(1,0)}
    for r in range(1,12):
        pairs = {(h*x % 25, (v+var(x,25)) % 25)
                 for h,v in pairs for x in range(1,25) if x % 5}
        if r <= 10:
            assert (1,10) not in pairs
        if r == 10:
            assert sorted(v for h,v in pairs if h==1 and v%5==0) == [0,5]
            assert len(pairs)==468
        if r == 11:
            assert len(pairs)==500
        if r >= 10:
            print("mod 25,",r,"donors, targets",len(pairs),"/ 500")
    tests = 0
    for p in range(17,501):
        if not prime(p):
            continue
        tests += 1
        steps = {(var(q,p)+var(pow(q,-1,p),p)) % p for q in range(1,p)}
        sums = {(var(q,p)+var(pow(q,-1,p),p)) % p
                for q in range(1,p) if pow(q,4,p)!=1}
        for _ in range(4):
            sums = {(x+y) % p for x in steps for y in sums}
        assert len(sums) == p
    print("Five inverse pairs including one regular pair:", tests, "primes 17 through 500")
    for p in (5,7,11,13):
        a = next(x for x in range(1,p) if (x*x+3*pow(x,-2,p)-4) % p)
        m = p*p
        lifts = {(x*y % m, (var(x,m)+var(y,m)) % m)
                 for x in range(1,m,p) for y in range(a,m,p)}
        assert len(lifts) == m
        assert all(h % p == a and v % p == (var(1,p)+var(a,p)) % p for h,v in lifts)
    print("Two free columns lift every next digit at 5, 7, 11, 13")


def convolution(p,k,r):
    curve = []
    for a in range(1,p):
        q = next(x for x in range(9, 9+2*p, 2) if x % p == a)
        f = coordinates(q,k)[1]
        curve.append((a,)+tuple(t.numerator*pow(t.denominator,-1,p) % p for t in f[2:]))
    hist = Counter({(1,)+(0,)*(k-1):1})
    for _ in range(r):
        tmp = Counter()
        for x,n in hist.items():
            for y in curve:
                tmp[(x[0]*y[0] % p,)+tuple((x[j]+y[j]) % p for j in range(1,k))] += n
        hist = tmp
    total = (p-1)*p**(k-1)
    assert sum(hist.values()) == (p-1)**r
    print("p k r", p,k,r, "targets",len(hist),"/",total,
          "min",min(hist.values()) if len(hist)==total else 0, "max",max(hist.values()))
    return len(hist) == total


def witness():
    # This is the product-one variance-ten target modulo 25.
    qs = (13,17,23,37,43,47,53,67,83,113,9)
    w = ()
    h,d,e = 1,0,0
    for q in qs:
        v = donor(q)
        a,b,c = series(v,3)
        assert a == count(v,False) == q and b == derivative(q)
        assert gcd(h,q)==1
        h,d,e = h*a, d*a+h*b, e*a+d*b+h*c
        w = join(w,v) if w else v
        count.cache_clear()
        cut.cache_clear()
    s = 180
    w = join(w,tight(s))
    p,E = d+s*h,e+s*d+s*(s+1)//2*h
    assert max(Counter(w).values())<=2
    sys.setrecursionlimit(max(4000,sys.getrecursionlimit()))
    assert count(w,False) == h and series(w,3) == (h,p,E)
    count.cache_clear()
    cut.cache_clear()
    assert (h%25,p%25,E%25)==(1,1,6)
    assert h == 113929939008990351 and p == 36782753232731927851
    assert (2*h*E-p*(p+h)) == 2*h*e-d*(d+h) and E%p
    # Complete factorization and a certificate of full multiplicative order.
    factors = [2,3,3,5,5,11,13,79,2207,3613,907399]
    assert prod(factors)==p-1 and all(prime(t) for t in factors)
    a = next(a for a in range(2,200) if pow(a,p-1,p)==1 and
             all(gcd(pow(a,(p-1)//t,p)-1,p)==1 for t in set(factors)))
    print("11-branch witness by joins and direct inverse recursion, length",len(w),"h",h,"p",p,"E",E)
    print("mod 25 triple", (h%25,p%25,E%25),"offset",E%p,"order certificate base",a)



def overlap():
    # Composite donors, including prime powers, with overlapping factors.
    rows = []
    for b in (101,103,107,109):
        for q in (9,15,21,25,27,35,45,49):
            for r in (11,13,25,33,35,55,77):
                if gcd(q,r) > 1:
                    continue
                C = q*r
                for db in (1,2,3):
                    rows.append((b,C,db,C*db+b*(q*derivative(r)+r*derivative(q)),q,r))
    shared = compatible = 0
    for b,C,db,D,q,r in rows:
        for B,A,dB,E,u,v in rows:
            g = gcd(b*C,B*A)
            if g == 1:
                continue
            shared += 1
            if (D-E) % g:
                continue
            compatible += 1
            if b == B:
                assert dB == C*db*pow(A,-1,b) % b
            else:
                t = next(i for i in range(2,g+1) if g % i == 0)
                assert (b*(r if q % t == 0 else q)-B*(v if u % t == 0 else u)) % t == 0
    assert 0 < compatible < shared
    print("Composite donor pairs with shared factors",shared,"compatible",compatible)


if __name__ == "__main__":
    exact()
    elementary()
    witness()
    for p,k,r in ((7,2,5),(11,2,5),(11,3,7)):
        assert not convolution(p,k,r)
    for p,k,r in ((31,2,5),(17,3,7)):
        assert convolution(p,k,r)
    overlap()
