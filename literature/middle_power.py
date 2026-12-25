"""Independent checks for middle-power.md. Python 3.9+, no external packages."""
from collections import Counter
from functools import lru_cache
from itertools import product as cartesian_product
from math import comb, prod

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def inputs(counts, w=()):
    if not sum(counts):
        yield w
        return
    for i, c in enumerate(counts):
        if c:
            counts[i] -= 1
            yield from inputs(counts, w+(i+1,))
            counts[i] += 1


def forward(w, m):
    stack, out = [], []
    for x in w:
        while stack and (stack[-1] < x or stack[-m:] == [x]*m):
            out.append(stack.pop())
        stack.append(x)
    return tuple(out + stack[::-1])


@lru_cache(None)
def counts(w, m):
    """Maximum-gap recursion directly on a word with multiplicities at most 3."""
    if not w:
        return 1
    x = max(w)
    if x != w[-1]:
        return 0
    if m == 1:
        # Split at the last input maximum.
        return sum(counts(w[:i], 1)*counts(w[i:-1], 1)
                   for i in range(len(w)) if x not in w[i:-1])
    a = w.count(x)
    assert a <= 3
    if w[-a:] == (x,)*a:
        return slots(w[:-a], min(a, m)+1, m)
    if m == 2 and a == 3 and w[-2:] == (x, x):
        # The first maximum was emitted by reading the third.
        i = w.index(x)
        return slots(w[:i], 3, m)*counts(w[i+1:-2], m)
    return 0


@lru_cache(None)
def slots(w, r, m):
    if r == 1:
        return counts(w, m)
    return sum(counts(w[:i], m)*slots(w[i:], r-1, m) for i in range(len(w)+1))


def direct(w, m, depth):
    """Recover nonempty cuts by inverting the binomial transform on weak cuts."""
    out = []
    for j in range(depth+1):
        out.append(slots(w, j+1, m) - sum(comb(j+1, i+1)*x for i,x in enumerate(out)))
    return tuple(out)


def clear():
    counts.cache_clear()
    slots.cache_clear()


def product(a, b, depth):
    out = [0]*(depth+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j <= depth:
                out[i+j] += x*y
    return tuple(out)


def tight_poly(n, depth):
    return tuple(comb(n-1, j) for j in range(depth+1))


def jet(left, right, m, a, depth):
    """Polynomial-part formula in the note through degree depth."""
    assert min(len(left), len(right)) >= depth+min(m, a)
    R = product(left, right, depth+min(m, a)-1)
    out = [0]*(depth+1)
    for i in range(1, a+1):
        h = 1+min(m, i)
        v = [0]*(depth+1)
        for j, val in enumerate(R):
            for k in range(h+1):
                if 0 <= 2+j-k <= depth:
                    v[2+j-k] += comb(h, k)*val
        tail = (1,) if a == i else (0,)+tight_poly(a-i, depth)
        for j, val in enumerate(product(v, tail, depth)):
            out[j] += val
    return tuple(out)


def join(left, right, a):
    up = tuple(x+max(right) for x in left)
    return up + right + (max(up)+1,)*a


def tight(labels):
    labels = tuple(sorted(labels))
    assert len(labels)%2
    n = len(labels)//2
    w = (labels[n],)
    for i in range(1, n+1):
        w += (labels[n-i], labels[n+i])
    assert w[-1] == max(labels)
    return w


def Q(w):
    x = max(w)+1
    return (x,)+w+(x,)


def block(n,j):
    assert n%2 and 0 <= j <= min(2, (n+1)//2)
    leaves = [(2,1,2,2)]*j + [(1,)]*((n+1)//2-j)
    v = leaves[0]
    for leaf in leaves[1:]:
        v = join(v,leaf,1)
    assert len(v) == n+3*j
    return v


def family(n,k,j,ts):
    a = join(Q(block(n,j)),block(k,2-j),1)
    for t in ts:
        a = join(a,join(block(t,1),(1,),2),1)
    p = a
    for _ in range(len(ts)+4):
        p = Q(p)
    freq = Counter(p)
    singles = sorted(v for v,c in freq.items() if c == 1)
    doubles = sorted(v for v,c in freq.items() if c == 2)
    assert len(singles) == n+k+1+sum(t+2 for t in ts)
    assert len(doubles) == 2*len(ts)+5
    assert doubles[-2] > max(singles)
    h = 2 if len(singles)%2 else 1
    r1 = tight(singles+doubles[h:-1])
    r2 = tight(singles+doubles[:h])
    assert r1[-1] > max(r2)
    r = r1+r2+(doubles[-1],)
    assert p[-1] == r[-1] == max(p) == max(r)
    v = p+r+(max(p)+1,)*3
    K = n+k+sum(ts)+5*len(ts)+9
    assert len(v) == 3*K and len(set(v)) == K
    assert set(Counter(v).values()) == {3}
    return v,p,r


def check_equal_boundary(p,r):
    # Every crossing piece ending before the last letter of r fails
    # the final maximum condition. Test those reaching the last letter.
    for m in (1,2,3):
        assert all(not counts(p[i:]+r,m) for i in range(len(p)))


def check_example(n,k,j,ts,full):
    v,p,r = family(n,k,j,ts)
    K = len(v)//3
    check_equal_boundary(p,r)
    expected = (1, (n+1+3*j)*prod(t+5 for t in ts), 3**(len(ts)+2))
    actual = tuple(counts(v,m) for m in (1,2,3))
    assert actual == expected, (n,k,j,ts,actual,expected)
    for m in (1,2,3):
        cp = direct(p,m,2)
        cr = direct(r,m,2)
        assert cr == tight_poly(len(r),2)
        if m == 2:
            assert cp[:2] == (0,expected[1])
        if m == 3:
            assert cp == (0,0,expected[2])
        assert jet(cp,cr,m,3,0)[0] == actual[m-1]
    depth = 3*K-1 if full else 4
    endpoint = tuple(direct(v,m,depth) for m in (1,3))
    assert endpoint[0] == tight_poly(len(v),depth)
    clear()
    return actual[1],endpoint


def check_family(K,s,full):
    vals, ref, total = set(), None, 0
    target = K-9-5*s
    for params in cartesian_product(range(1,target,2),repeat=s+1):
        n,*ts = params
        k = target-sum(params)
        if k <= 0:
            continue
        for j in (1,2):
            if n < 2*j-1:
                continue
            val,endpoint = check_example(n,k,j,ts,full)
            if ref is None:
                ref = endpoint
            assert ref == endpoint
            vals.add(val)
            total += 1
    assert total > 0
    if not s:
        assert vals == set(range(5,K-5,2)) | set(range(10,K-2,2))
        assert set(range(9,K-4)) <= vals
    print("K",K,"H",3**(s+2),"words",total,"degrees",len(ref[0]),
          "distinct",len(vals),"M",sorted(vals) if len(vals)<16 else (min(vals),max(vals)))


if __name__ == "__main__":
    ws = list(inputs([3]*3))
    for m in (1,2,3):
        hist = Counter(forward(w,m) for w in ws)
        assert all(counts(w,m) == hist[w] for w in ws)
    print("Three-capacity forward and inverse checks",len(ws),"words")
    clear()
    for m in (1,2,3):
        y = (2,1,2,2)
        pre = [w for w in inputs([1,3]) if forward(w,m)==y]
        assert direct(y,m,3) == ((0,3,3,1) if m==3 else (1,3,3,1))
        print("Capacity",m,"preimages of 2122",pre)
    for n in range(1,12,2):
        for j in range(min(2,(n+1)//2)+1):
            b = block(n,j)
            for m in (1,2,3):
                base = tight_poly(len(b)-3*j if m==3 else len(b),len(b)-1)
                if m==3:
                    for _ in range(j):
                        base = product(base,(0,3,3,1),len(b)-1)
                assert base == direct(b,m,len(b)-1)
                q = list(product(base,(1,2,1),len(b)+1))
                if m>1:
                    q[0]=0
                assert tuple(q) == direct(Q(b),m,len(b)+1)
            clear()
    print("Full block and Q identities through 11 singleton labels")
    for K,s in ((11,0),(13,0),(15,0),(17,0),(19,0),(21,1),(25,2)):
        check_family(K,s,True)
    for K,s in ((35,0),(31,1),(31,2),(35,3)):
        check_family(K,s,False)
    v,_,_ = family(5,1,1,[])
    print("Example with T=1, M=H=9:", *v)
