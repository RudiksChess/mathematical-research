"""Finite certificates for the proposed Rompich branch theorem (Python 3.9+)."""
from collections import Counter
from math import gcd, comb

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def units(m):
    return [x for x in range(1, m) if gcd(x, m) == 1]


def value(x, m):
    return (x*x+2-3*pow(x, -2, m))*pow(48, -1, m) % m


def slope(x, p):
    return (x*x+3*pow(x, -2, p)) % p


def regular(p, r):
    """All targets admitting two different Jacobian slopes, as one bitset per product."""
    choices = [(x, value(x,p), slope(x,p)) for x in units(p)]
    mask = (1 << p)-1
    states = {(x,a): 1 << v for x,v,a in choices}
    for _ in range(r-1):
        nxt = {}
        for (h,t),bits in states.items():
            for x,v,a in choices:
                key = (h*x % p, t if t == a else -1)
                newbits = ((bits << v) | (bits >> (p-v))) & mask
                nxt[key] = nxt.get(key,0) | newbits
        states = nxt
    return {(h,v) for h in units(p) for v in range(p)
            if not (states.get((h,-1),0) >> v) & 1}


def regular_direct(p,r):
    steps = [(x,value(x,p),slope(x,p)) for x in units(p)]
    states = set(steps)
    for _ in range(r-1):
        states = {(h*x % p,(u+v) % p,t if t==a else -1)
                  for h,u,t in states for x,v,a in steps}
    return {(h,v) for h in units(p) for v in range(p) if (h,v,-1) not in states}


def regular_pair_first(p):
    # Permute two distinct slopes to the first two positions and use raw cuts.
    data = [(x,via_cuts(x,p),slope(x,p)) for x in units(p)]
    pairs = {(x*y%p,(u+v)%p) for x,u,a in data for y,v,b in data if a!=b}
    for r in range(3,8):
        pairs = {(h*x%p,(u+v)%p) for h,u in pairs for x,v,_ in data}
        if len(pairs)==p*(p-1):
            return r  # appending ones preserves regularity
    raise AssertionError(p)


def upper():
    bad5 = {(1,0),(1,4),(2,1),(2,2),(3,1),(3,2),(4,0),(4,4)}
    bad7 = {(3,6),(4,6)}
    for r,p,bad in [(7,5,bad5),(7,7,bad7),(8,5,bad5-{(2,1),(3,1)}),
                    (8,7,set()),(11,5,set()),(11,7,set())]:
        assert regular(p,r)==regular_direct(p,r)==bad
        print("r",r,"p",p,"missing regular targets",sorted(bad))
    primes = [p for p in range(11,128) if all(p%d for d in range(2,p))]
    for p in primes:
        assert not regular(p,7), p
    print("r 7 full regular coverage at", len(primes), "primes from 11 to 127")
    print("Independent first-pair check, counts by sufficient length",
          sorted(Counter(regular_pair_first(p) for p in primes).items()))
    for r,c in ((7,3),(8,1),(11,0)):
        allowed = [set(range(c+1))]
        for p in (5,7):
            bad = regular_direct(p,r)
            local = [{j for j in range(c+1) if (h,(v-2*j)%p) not in bad}
                     for h in units(p) for v in range(p)]
            allowed = [a & b for a in allowed for b in local]
        assert all(allowed)
        print("r",r,"budget",c,"minimum shared choices",min(map(len,allowed)))
    assert 100*127**6 > 95*128**6
    assert 100**2 * 1024**2 < 71**2 * 128**3
    assert 100*4**7 < 128**4


def via_cuts(x,m):
    """Recompute the local invariant from the polynomial's binomial sums."""
    q = x
    while q<9 or q%2==0:
        q += m
    k = (q+1)//2
    powers = list(range(2,k+1))+list(range(2,k+2))
    h,d,e = (sum(comb(i+j-1,j) for i in powers) for j in range(3))
    assert h==q
    return (2*h*e-d*(d+h))*pow(h,-2,m) % m


def missing(r,m,h,v):
    """Forward modular recurrence, checked separately by splitting the tuple in two."""
    step = [(x,value(x,m)) for x in units(m)]
    reach = {(1,0)}
    for _ in range(r):
        reach = {(a*x%m,(s+u)%m) for a,s in reach for x,u in step}
    allowed = {j for j in range(r+1) if (h,(v-2*j)%m) in reach}
    # Independent calculation using raw weak-cut coefficients and unordered halves.
    from itertools import combinations_with_replacement
    from math import prod
    terms = [(x,via_cuts(x,m)) for x in units(m)]
    def half(n):
        return {(prod(x for x,u in t)%m,sum(u for x,u in t)%m)
                for t in combinations_with_replacement(terms,n)}
    left = half(r//2)
    right = left if r%2==0 else half(r-r//2)
    check = {j for j in range(r+1) if any(
             (h*pow(x,-1,m)%m,(v-2*j-s)%m) in right for x,s in left)}
    assert allowed==check
    print("r",r,"mod",m,"target",(h,v),"possible j",sorted(allowed))
    return allowed


def lower():
    assert 0 not in missing(10,25,1,10)
    s = missing(7,25,2,11)
    t = missing(7,7,3,1)
    assert s & t & {0,1,2} == set() and 3 in s & t
    a = missing(6,25,1,1)
    b = missing(6,7,1,5)
    c = missing(6,169,1,17)
    assert (a,b,c)==({0,2,5},{1,2,3,4,5,6},{0,1,3,4,6})
    assert not a & b & c
    assert 25*7*169==29575
    assert [14551%m for m in (25,7,169)]==[1,5,17]
    assert (2*22064-2)%29575==14551


def words():
    """Optional repo-only check of all corrected products in a small example."""
    from local_branching import above, count, cut, donor, fresh, join, series, tight
    for switches in range(8):
        w = ()
        for i,q in enumerate((13,19,33)):
            v = above(donor(q),(0,))
            if (switches >> i) & 1:
                v = v[-1:]+v+(0,)+fresh(v)*2
            else:
                v = join(v,(0,0))
            w = join(w,v) if w else v
        w = join(w,tight(33))
        h,d,e = series(w,3)
        assert count(w,False)>0 and max(Counter(w).values())<=2
        assert (h,d)==(8151,511801)
        assert e==16478156+(bin(switches).count("1")-2)*h
        count.cache_clear()
        cut.cache_clear()
    print("Direct word checks passed for all 8 switch settings")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--words",action="store_true",help="also use the repo's inverse recurrence")
    args = parser.parse_args()
    upper()
    lower()
    if args.words:
        words()
