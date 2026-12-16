"""Check the large-sieve margins and finite product-energy identities exactly."""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations, product
from math import gcd, prod

if not __debug__:
    raise SystemExit("Enable assertions")


def margins():
    a, alpha, rho = R(".161"), R(".00372"), R(".03775")
    assert rho == R("3.02")/80 and 5*rho < 1
    floor = a*(1+5*rho-alpha)
    max5 = 1-5*a*(1-alpha)
    max4 = 1-a*(3+rho-5*alpha)
    extra = 1-a*(6+4*rho-6*alpha)
    k5, k4 = R(".1979"), R(".5138")
    assert k5>floor and k4>2*a
    box = max5-a*(4*rho-2*alpha)
    exceptional = max5-a*(1+5*rho)
    savings = [a*alpha, max4-k4, extra, max5-k5, box-R(".1748"), exceptional]
    assert min(savings)>R(".00008")
    for tag,x in [('floor for 5',floor),('cutoff for 5',max5),
                  ('cutoff for 4',max4),('extra saving for 4',extra),('box cutoff for 5',box),
                  ('exceptional saving for 5',exceptional)]:
        assert (10**8*x).denominator == 1
        print(tag, int(x*10**8), 'in units of 1e-8')


def local(p, r, s, m):
    """Match phase t r (d-d')/h after unit reindexing, with s for d'."""
    frequencies = Counter()
    for h, labels in p.items():
        for x,y in product(labels,repeat=2):
            d = ((r*x-s*y)*pow(m,-1,h))%h
            frequencies[R(d,h)] += 1
    assert frequencies[0] <= sum(map(len,p.values()))
    if r==s:
        assert frequencies[0] == sum(map(len,p.values()))
    del frequencies[0]
    assert sum(v*v for v in frequencies.values()) <= sum(len(z)**3 for z in p.values())
    return frequencies


def check():
    # A product of characters is recorded by its frequency modulo one.
    pools = [{5:[1,2],7:[2,4,6]}, {11:[5,6],13:[1]},
             {17:[5,9,10]}, {19:[1,5]}, {23:[11,21]}]
    cases = 0
    for j in [4,5]:
        active = pools[:j]
        passive = (29,31,37) if j==4 else (1,)
        for r,s,m in product(passive,passive,[1,2,3,83]):
            errors = [local(p,r,s,m) for p in active]
            for i,l in combinations(range(j),2):
                left,right = errors[i],errors[l]
                sums = {(x+y)%1 for x,y in product(left,right)}
                assert len(sums)==len(left)*len(right)
                assert all((x+y).denominator == x.denominator*y.denominator
                           for x,y in product(left,right))
            for hs in product(*active):
                q = prod(hs)
                assert gcd(q,m)==1
                ds = [p[h] for p,h in zip(active,hs)]
                residues = [sum(d*(q//h) for d,h in zip(row,hs))%q for row in product(*ds)]
                assert len(residues)==len(set(residues))
                direct = Counter(((r*x-s*y)*pow(m,-1,q))%q
                                 for x,y in product(residues,repeat=2))
                expanded = Counter({0:1})
                for h,labels in zip(hs,ds):
                    piece = Counter(((r*x-s*y)*pow(m,-1,h))%h
                                    for x,y in product(labels,repeat=2))
                    nxt = Counter()
                    for x,y in product(expanded,piece):
                        nxt[(x+y*(q//h))%q] += expanded[x]*piece[y]
                    expanded = nxt
                assert expanded == direct
                cases += 1
    print("factored phase checks including passive off-diagonal",cases)


def packing():
    boxes = 0
    for b,k,h in product([1,2,7,23],[1,5,9,16],[5,11,17,29]):
        pts = [(m,t) for m in range(1,b+1) for t in range(-k,k+1)
               if t and gcd(m,t)==1 and m%h]
        pts.sort(key=lambda p: R(p[1],p[0]))
        for y in range(h):
            rows = [(m,t) for m,t in pts if (t-y*m)%h==0]
            det = [m*u-t*n for (m,t),(n,u) in zip(rows,rows[1:])]
            assert all(d>=h and d%h==0 for d in det)
            assert sum(det)<=4*b*k and (len(rows)-1)*h<=4*b*k
        boxes += 1
    print("primitive packing cases",boxes)


if __name__=="__main__":
    margins()
    check()
    packing()
