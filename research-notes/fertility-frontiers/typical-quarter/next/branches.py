"""Exact certificate for branches.md, Python 3.9+, standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import factorial

if not __debug__:
    raise SystemExit("Run without -O")

B, D, N, K = 700, 9, 119, 14
S = 10**40
U = Q(1, 45)
Z, C, R = 1 / (1-U), 1-U+U**2, U*(1-U)


def ceildiv(a, b):
    return -((-a)//b)


@lru_cache(None)
def rule(d, donors, n, j):
    """Return (root cap index, debt shift). Shift is applied before capping."""
    m = d + n//2
    assert n != 1 and m > 0 and 2*j <= m
    double = int(2*j == m)
    b = m - 1 - 2*j + double
    r = donors + n//2 - n%2
    matches = min(donors, (r+b)//2)
    if matches and m-matches == 1 and r == matches:
        matches -= 1
    return double, j-matches


def product(v, w):
    return tuple(sum(v[k]*w[i-k] for k in range(i+1))
                 for i in range(min(len(v), len(w))))


def correct(v):
    return tuple(x-y+z for x,y,z in zip(v,(0,)+v,(0,0)+v))


def lift(v):
    return tuple(accumulate(v[1:]))


def times(g, h):
    return g[0]*h[0]//S, ceildiv(g[1]*h[1], S)


def ratio(g, f):
    return (g[0]*f.numerator//f.denominator,
            ceildiv(g[1]*f.numerator, f.denominator))


def value_lift(g, h):
    return ratio((g[0]-S*h, g[1]-S*h), 1/R)


def corrections():
    """A finite, child-closed subset giving a componentwise lower rebate."""
    unit = (1,) + (0,)*(1+2*(B.bit_length()-1))
    records = [[] for _ in range(B//2+1)]
    cells = []
    rebate = [0]*(K+2)
    counts = Counter()

    @lru_cache(None)
    def pad(n,j):
        if j:
            v, g = pad(n,j-1)
            return correct(v), ratio(g,C)
        if not n:
            return unit,(S,S)
        v,g = pad(n-1,0)
        return tuple(accumulate(v)), ratio(g,Z)

    def save(v, g, idx, loss):
        h = v[0]
        if h > B or idx > K+1:
            return
        assert 2 <= h and g[1] >= g[0] >= h*S
        assert g[1] <= 20000*S
        gain = S**3 // g[1]**2 - loss
        assert gain > 0
        rebate[idx] += gain
        counts[idx] += 1
        if h <= B//2:
            width = 2 + 2*((B//h).bit_length()-1)
            assert len(v) >= width
            records[h].append((v[:width],g,idx))

    def build(v,g,d,donors,debt,first,last):
        h, derivative = v[:2]
        for n in (0,*range(2,N+1)):
            m = d + n//2
            if not m:
                continue
            if derivative + (n-m//2)*h > B:
                break
            for j in range(m//2+1):
                if derivative + (n-j)*h > B:
                    continue
                cap, shift = rule(d,donors,n,j)
                idx = max(cap,debt+shift)
                if idx > K+1:
                    continue
                w,a = pad(n,j)
                f = lift(product(v,w))
                assert f[0] == derivative + (n-j)*h >= 2*h
                q = times(g,a)
                assert q[0] > 0
                val = value_lift(q,h)
                loss = ceildiv(S**3 * R.numerator**2,
                               q[0]**2 * R.denominator**2)
                save(f,val,idx,loss)
                if not cap and (d or n != 2):
                    save(lift(correct(f)),value_lift(ratio(val,C),f[0]),
                         max(1,idx),0)
        if d == D:
            return
        for i in range(first,last):
            a,p,k = cells[i]
            if h*a[0] > B//2:
                break
            t = product(v,a)
            if t[1]-((d+1)//2)*t[0] <= B:
                build(t,times(g,p),d+1,donors+(k==0),
                      debt+max(0,k-1),i,last)

    build(unit,(S,S),0,0,0,0,0)
    for h in range(2,B//2+1):
        for v,g,k in records[h]:
            cells.append((v,g,k))
            build(v,g,1,int(k==0),max(0,k-1),0,len(cells))
    print("Finite trees by state", [counts[k] for k in range(K+2)])
    print("Total finite trees",sum(counts.values()))
    return rebate


def coefficients():
    a = Counter()
    for d in range(D+1):
        for n in (0,*range(2,N+1)):
            m = d + n//2
            if not m:
                continue
            for j in range(m//2+1):
                cost = (R/Z**n/C**j)**2
                for l in range(d+1):
                    cap, shift = rule(d,l,n,j)
                    if shift <= K+1:
                        v = cost / (factorial(l)*factorial(d-l))
                        a[l,d-l,cap,shift] += S*v.numerator//v.denominator
    return a


def iterate(x, a, c):
    limit = K+1+D
    donors = [S]
    poly = [[S]+[0]*limit]
    for _ in range(D):
        donors.append(donors[-1]*x[0]//S)
        v = poly[-1]
        poly.append([sum(v[i-k]*x[k+1] for k in range(min(K,i)+1))//S
                     for i in range(limit+1)])
    y = c.copy()
    for (l,r,cap,shift), scalar in a.items():
        b = scalar*donors[l]//S
        for e in range(K+2-shift):
            y[max(cap,e+shift)] += b*poly[r][e]//S
    return y


def certify():
    raw = corrections()
    c = [v//(S//10**6)*(S//10**6) *995//1000 for v in raw]
    print("Lower rebates, millionths", [v//(S//10**6) for v in c])
    assert Q(199,200)**2000 * 20000 < 1
    assert Z**N / R < 20000
    a = {k:t*995//1000 for k,t in coefficients().items()}
    x = [0]*(K+2)
    for i in range(1,60):
        y = iterate(x,a,c)
        assert all(yi >= xi for xi,yi in zip(x,y))
        x = y
        if i%5 == 0 or x[0] > 2300*S:
            print("Iteration",i,"donor mass floor in millionths",x[0]//(S//10**6))
        if x[0] > 2300*S:
            assert x[0]*R.numerator**2 * 199 > S*R.denominator**2 * 200
            return
    raise AssertionError("Threshold not reached")


def word_tests():
    """Uncompress small trees, checking the construction by direct inversion."""
    from itertools import combinations_with_replacement
    @lru_cache(None)
    def count(w, hare):
        if not w:
            return 1
        m = max(w)
        if w[-1] != m:
            return 0
        p = w[:-1]
        return sum(count(p[:i],hare)*count(p[i:],hare) for i in range(len(w))
                   if m not in (p[:i] if hare else p[i:]))
    def jets(w):
        h = lambda u:count(u,True)
        return (h(w),sum(h(w[:i])*h(w[i:]) for i in range(len(w)+1)),
                sum(h(w[:i])*h(w[i:j])*h(w[j:]) for i in range(len(w)+1)
                    for j in range(i,len(w)+1)))
    def lower(a,b):
        return tuple(x-max(b)+min(a,default=0)-1 for x in b)
    def attach(a,b):
        assert a[-1]==max(a) and a.count(a[-1])==1
        return a+lower(a,b[:-1])+(a[-1],)
    def realize(children,n,j,second=False):
        donors=[w for w,k in children if k==0]
        single=[(1,)]*(n//2-n%2)
        other=[w for w,k in children if k>0]+[(1,1)]*(n%2)
        a,delta=rule(len(children),len(donors),n,j)
        k=max(a,int(second),sum(max(0,s-1) for _,s in children)+delta)
        t=j-delta
        pairs=donors[:t]
        singles=single+donors[t:]
        s=min(t,len(singles))
        blocks=[attach(x,y) for x,y in zip(singles,pairs)]+singles[s:]+other
        w=()
        for b in blocks:
            w+=lower(w,b)
        for q in pairs[s:]:
            w=attach(w+(max(w)+1,),q)
        m=len(children)+n//2
        for _ in range((m-1-2*j+a)-(t-s)):
            w+=(max(w)+1,)
        for _ in range(j-a):
            w+=(max(w)+1,)*2
        if k==0:
            assert count(w,False)>0 and count(w,True)>0
        w+=(max(w)+1,)*(1+a+int(second))
        assert max(Counter(w).values())<=2
        pieces=[0]
        for i in range(1,len(w)+1):
            pieces.append(1+min(pieces[h] for h in range(i) if count(w[h:i],False)))
        assert pieces[-1]<=max(1,k)
        p=(1,0,0,0,0)
        for _ in range(n):
            p=tuple(accumulate(p))
        for _ in range(j):
            p=correct(p)
        for sub,_ in children:
            @lru_cache(None)
            def cuts(v,r):
                if r==0:
                    return count(v,True)
                return sum(count(v[:i],True)*cuts(v[i:],r-1) for i in range(len(v)+1))
            p=product(p,tuple(cuts(sub,i) for i in range(5)))
        g=lift(p)
        if second:
            g=lift(correct(g))
        assert jets(w)==g[:3] and g[0]>0
        return w,k
    sample=[realize([],2,0),realize([],3,0,True),realize([],8,2)]
    assert [k for w,k in sample]==[0,1,2]
    cases=0
    for d in range(4):
        for children in combinations_with_replacement(sample,d):
            for n in (0,2,3,4,5,6):
                m=d+n//2
                if m:
                    for j in range(m//2+1):
                        realize(children,n,j)
                        cases+=1
                        if 2*j<m and (n!=2 or d):
                            realize(children,n,j,True)
                            cases+=1
            count.cache_clear()
    print("Independent direct word checks",cases)


if __name__ == "__main__":
    certify()
    word_tests()
