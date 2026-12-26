"""Check the three-length construction of middle-twelve.md. Python 3.10+."""
from collections import Counter
from itertools import product
from math import comb

from completion_attack import Table, reset
from middle_power import Q, join, tight
from small import unit

if not __debug__:
    raise SystemExit("Assertions required")


def factor(n, *polys):
    result = [comb(n,j) for j in range(n+1)]
    for p in polys:
        out = [0]*(len(result)+len(p)-1)
        for i,x in enumerate(result):
            for j,y in enumerate(p):
                out[i+j] += x*y
        result = out
    return result


def construct(a,b,d,N):
    z2 = Q((1,))
    y0 = tuple(i+1 for i in join(z2,unit(a),1))
    gap = y0+(1,max(y0),max(y0))
    n = len(gap)
    assert n == a+7
    assert Table(gap,2).all_cuts()[:2] == (2,2*n-9)
    assert Table(gap,3).all_cuts()[:3] == (0,0,6)
    y = tuple(i+max(gap) for i in unit(b))
    x = y+gap+(max(y),max(y))
    assert Table(x,2).all_cuts()[0] == 2*b
    p = Q(join(x,unit(d),1))
    base = join(p,z2,1)
    # Complete on precisely N labels, testing both parity cases.
    f = Counter(Counter(base).values())
    doubles = f[2]+3
    doubles += 1-doubles%2
    left = N-doubles-f[3]-1-f[1]
    assert left >= 0
    if left%2:
        base = join(base,(1,1),1)
    for _ in range(left//2):
        base = join(base,(1,),1)
    while Counter(Counter(base).values())[2] < doubles:
        base = Q(base)
    s = sorted(i for i,j in Counter(base).items() if j==1)
    e = sorted(i for i,j in Counter(base).items() if j==2)
    k = 2 if len(s)%2 else 1
    last = tight(s+e[k:-1])+tight(s+e[:k])+(e[-1],)
    final = base+last+(max(base)+1,)*3
    assert len(final)==3*N and set(Counter(final).values())=={3}
    t,m,h = [Table(final,r).all_cuts() for r in (1,2,3)]
    assert (t[0],m[0],h[0]) == (1,0,12)
    reset()
    return (t,h),m[::-1]


def recover(prefix,L):
    # Undo (3) directly after multiplication by w^(L-1) G(t)(1+2t)/w^4.
    g,z,r = (1,1,1),(1,2),(1,3,3,1,1)
    fixed = factor(L-10,g,z,g,z,r)
    diff = [x-y for x,y in zip(fixed,prefix)]
    def first():
        return next((j for j,v in enumerate(diff) if v),None)

    def remove(j,p):
        for k,v in enumerate(p,j):
            if k >= len(diff):
                break
            diff[k] -= v

    i = first()
    if i is None:
        return ()
    n = i-1
    remove(i,factor(L-5-i,g,z,(2,2*n-5)))
    j = first()
    if j is None:
        return (n-7,)
    b = j-n-2
    remove(j,factor(L-3-j,g,z,(2,)))
    k = first()
    if k is None:
        return (n-7,b)
    d = k-n-b-4
    remove(k,factor(L-4-k,g,z,(2*b,)))
    assert not any(diff)
    return (n-7,b,d)


def run(N):
    values = []
    endpoints = None
    for a,b,d in product((1,3,5,7),repeat=3):
        end,rev = construct(a,b,d,N)
        if endpoints is None:
            endpoints=end
        assert endpoints == end
        assert recover(rev,3*N) == (a,b,d)
        labels = (a+8,a+b+9,a+b+d+11)
        for i in labels:
            q = labels.index(i)
            assert recover(rev[:i],3*N) == (a,b,d)[:q]
            assert recover(rev[:i+1],3*N) == (a,b,d)[:q+1]
        values.append(rev)
    assert len(set(values)) == 64
    print("N",N,"(T,M,H)",(1,0,12),"one endpoint pair,",len(values),"recovered triples")
    print("distinct reversed prefixes",[(i,len({r[:i+1] for r in values}))
                                         for i in (8,9,11,15,20,25,30,32,3*N-1)])


if __name__ == "__main__":
    run(43)
    run(44)
