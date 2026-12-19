"""Finite tests of the square construction. Python 3.9+ with assertions."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, isqrt


def tight(j):
    assert j >= 2
    w = (1,) * (1 + j % 2)
    for _ in range((j - 2) // 2):
        w = (max(w)+1,) + w + (max(w)+2,)
    return w


def as_labels(w, labels):
    assert len(set(w)) == len(labels)
    mapping = dict(zip(sorted(set(w)), labels))
    return tuple(mapping[x] for x in w)


def join(x, y):
    x = as_labels(x, range(max(y)+1, max(y)+1+len(set(x))))
    return x + y + (max(x)+1,)


def lift(x):
    return x + (max(x)+1,)


def post(x, quiet):
    v = max(x)+1
    if quiet:
        return (v+1, v) + lift(x) + (v+2, v+2)
    return lift(x)


def shared(x, y):
    assert x[-1] == max(x) and x.count(x[-1]) == 1
    assert y[-1] == max(y) and y.count(y[-1]) == 1 and len(y) > 1
    v = max(y)+len(set(x))+1
    x = as_labels(x, range(v-len(set(x))+1, v+1))
    return x + y[:-1] + (v,v+1)


def pad(x, j):
    assert j >= 4
    if j % 2:
        x = shared(tight(5), x)
        j -= 5
    for _ in range(j//2):
        x = shared(tight(2), x)
    return x


def complete(x):
    missing = sorted(i for i,c in Counter(x).items() if c == 1)
    n = len(missing)
    if n % 2:
        c = as_labels(tight(n+1), missing)
    else:
        c = as_labels(tight(n+3), [0]+missing)
    a = max(x)+1
    return (a,) + x + (a,) + c + (a+1,a+1)


def cuts(w, hare, depth=1):
    """Compute inverse counts directly, without using the series formulas."""
    assert max(Counter(w).values(),default=0)<=2
    earlier = [w.index(t) if w.index(t)<i else -1 for i,t in enumerate(w)]
    @cache
    def f(i, j):
        if i == j:
            return 1
        m = w[j-1]
        if m < max(w[i:j]):
            return 0
        l,r = i,j
        if earlier[j-1]>=i:
            if hare:
                r=earlier[j-1]+1
            else:
                l=earlier[j-1]+1
        return sum(left*f(k,j-1) for k in range(l,r) if (left:=f(i,k)))
    @cache
    def g(i, r):
        if not r:
            return f(i,len(w))
        return sum(left*g(k,r-1) for k in range(i,len(w)+1) if (left:=f(i,k)))
    answer = tuple(g(0,r) for r in range(depth+1))
    f.cache_clear()
    g.cache_clear()
    return answer


def law(quiet):
    z = Fraction(50,49)
    S = z**3*(z-1+1/z) if quiet else 1
    R = S*(z**2 + z**3)
    Z = sum(1/(50*S*z**(s+1)*R**e)
            for s in range(2,201) for e in (0,1))
    assert Z > Fraction(5,4)
    return float(Z)


def coeff(degrees, r):
    return sum(comb(i+r-1,r) for i in degrees)


def poly_lift(degrees, quiet):
    out = []
    for j in degrees:
        if quiet:
            out.extend([4, j+5, *range(6,j+4)])
        else:
            out.extend(range(2,j+2))
    return out


def check_law(quiet):
    R = post((1,), quiet)
    side = poly_lift([2], quiet)
    assert sorted(side) == ([4,7] if quiet else [2,3])
    initial = post(tight(5), quiet)
    checked = 0
    for path in product(product((2,3), (0,1)), repeat=2):
        w = initial
        terms = poly_lift([5], quiet)
        for s, e in path:
            if e:
                w = join(w, R)
                terms = [i+j for i in terms for j in side]
            w = post(join(w,tight(s)), quiet)
            terms = poly_lift([i+s for i in terms], quiet)
        assert max(Counter(w).values()) <= 2
        assert cuts(w,True,3) == tuple(coeff(terms,r) for r in range(4))
        t_terms = [len(w)+1] if quiet else terms
        assert cuts(w,False,3) == tuple(coeff(t_terms,r) for r in range(4))
        checked += 1
    print("quiet =",quiet,"weight sum",law(quiet),"paths checked",checked)


def square():
    q0 = lift((1,2))
    p0 = lift(post((1,),True))
    assert cuts(q0,True) == cuts(q0,False) == (5,14)
    assert cuts(p0,True) == (11,49)
    assert cuts(p0[:-1],False) == (1,7)
    choices = {3919:(35,25), 4139:(36,26), 4909:(50,12)}
    for m,(k,i) in choices.items():
        assert all(m%t for t in range(2,isqrt(m)+1))
        ell = 5+2*k
        q, p = pad(q0,k), pad(p0,i)
        assert cuts(q,True) == (5,14+5*k)
        assert cuts(q,False) == (ell,(ell**2+6*ell+1)//4)
        assert cuts(p,True) == (11,49+11*i)
        assert cuts(p[:-1],False) == (1,i+7)
        v = shared(q,p)
        d = 399+55*(k+i)
        assert cuts(v,True) == (55,d)
        assert cuts(v,False,0) == (m,)
        for n in choices:
            j,r = divmod(n-d,55)
            assert not r and j>=2
            w = complete(join(v,tight(j)))
            assert set(Counter(w).values()) == {2}
            assert cuts(w,True,0) == (n,)
            assert cuts(w,False,0) == (m,)
            print("H",n,"T",m,"length",len(w),"k,i,j",k,i,j)


def audit_labels():
    """Reconstruct all quartic-cover labels as words, then invert each directly."""
    from uniform_labels import LIMIT, single, double, matching, join as convolution, pool
    required = pool()
    states = [{} for _ in range(LIMIT+1)]
    eligible = [[] for _ in states]

    def order(b):
        return 1+2*(LIMIT//b).bit_length()

    def remember(p, tree):
        b = p[1]
        if b > LIMIT:
            return
        assert len(p)>=order(b)
        key = p[:order(b)]
        if key not in states[b] or tree[0] == 'lift':
            states[b][key] = tree

    def build(tree):
        op = tree[0]
        if op == 'root':
            return (1,)*tree[1]
        x = build(tree[1])
        if op == 'lift':
            return lift(x)
        if op == 'repeat':
            return x+(max(x)+1,)*2
        y = build(tree[2])
        xy = join(x,y)[:-1]
        peak = max(xy)
        if op == 'join':
            return lift(xy)
        if op == 'twin':
            return xy+(peak+1,)*2
        assert op == 'match' and tree[1][0]=='lift'
        # Alternate matching layout. The donor is the higher word
        # and a copy of its maximum goes at the very beginning.
        return (peak,)+xy+(peak+1,)*2

    remember(tuple(range(1,1+order(2))), ('root',1))
    remember(tuple(comb(i+2,2) for i in range(order(3))), ('root',2))
    trees = {}
    for b in range(2,LIMIT+1):
        for p,tree in states[b].items():
            if p[2]%b in required.get(b,()):
                trees.setdefault((b,p[2]%b),tree)
            if b*2>LIMIT:
                continue
            remember(single(p),('lift',tree))
            remember(double(p),('repeat',tree))
            a=p[0]
            eligible[a].append((p,tree))
            for h in range(1,LIMIT//b+1):
                for q,other in eligible[h]:
                    c=q[1]
                    u=h*b+a*c
                    if u>LIMIT:
                        break
                    if a==h==1 and min(b,c)>3:
                        continue
                    v=convolution(p,q,order(u))
                    remember(v,('join',tree,other))
                    if 2*u<=LIMIT:
                        f=(0,v[0])+tuple(y-x for x,y in zip(v,v[1:]))
                        remember(double(f),('twin',tree,other))
                    if u+a*h<=LIMIT:
                        if tree[0]=='lift':
                            remember(matching(v),('match',tree,other))
                        elif other[0]=='lift':
                            remember(matching(v),('match',other,tree))

    assert set(trees)=={(a,d) for a,row in required.items() for d in row}
    lengths=[]
    for (b,d),tree in trees.items():
        w=build(tree)
        assert max(Counter(w).values())<=2
        h,c,e=cuts(w,True,2)
        t,a=cuts(w,False,1)
        assert h>0 and c==b and e%b==d and t>0 and a>0, (w,b,d,h,c,e,t,a)
        lengths.append(len(w))
    print('Directly verified offsets:', len(trees), 'longest prefix:',max(lengths))


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise RuntimeError("Assertions required")
    if sys.argv[1:]==['--audit-labels']:
        audit_labels()
    elif len(sys.argv)==1:
        check_law(False)
        check_law(True)
        square()
    else:
        raise SystemExit('Usage: python3 -B diagonals.py [--audit-labels]')
