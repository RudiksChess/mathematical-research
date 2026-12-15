"""Integer checks for rigidity.md (standard library, Python 3.9+)."""
from math import comb, isqrt


def lift(f, s, d):
    """Return cut coefficients after applying L(z^s K^d f)."""
    b, v, w, h = f
    x = v+s*b
    y = w+s*v+comb(s+1,2)*b
    r = h+s*w+comb(s+1,2)*v+comb(s+2,3)*b
    return x, x+y+d*b, x+y+r+d*(2*b+x)


def parent(k, eps):
    exponents = list(range(2,k+2))
    exponents[-1] += eps
    return tuple(sum(comb(i+j-1,j) for i in exponents) for j in range(4))


def check_formula(a, n, k, eps, d):
    # Clear denominators in the fourth-degree expression for N.
    # xi = U/(24 k²), T_3 = V/(2 k²)
    U = (24*d-1)*k*k+12*eps*(k*k-1)
    V = eps*(k*k-1)*(k*k-4)
    assert 576*k*k*n == (48*a**4-48*k*k*a*a+24*a*a*k**4-k**8 +
                         (24*a*a-2*k**4)*U-U*U+96*a*V)


def check(limit=10000):
    seen = {}
    counts = [0,0]

    def record(k, eps, s, d, triple):
        a, v, w = triple
        n = 2*a*w-v*(v+a)
        check_formula(a, n, k, eps, d)
        key = a, n
        assert key not in seen, (key, seen.get(key), (k,eps,s,d))
        seen[key] = k,eps,s,d
        counts[int(k>1)] += 1

    for a in range(2,limit+1):
        for d in range(1+int(a>=3)):
            # Initial operation and its virtual parent of mass one.
            direct = lift((1,0,0,0),a,d)
            assert direct == lift(parent(1,0),a-2,d)
            record(1,0,a-2,d,direct)
    for k in range(2,isqrt(2*limit)+1):
        for eps in range(1+int(k>=3)):
            f = parent(k,eps)
            assert f[:3] == lift((1,0,0,0),k,eps)
            for s in range((limit-f[1])//k+1):
                for d in (0,1):
                    if (s==1 and not d) or (not s and d):
                        continue
                    record(k,eps,s,d,lift(f,s,d))
    print('Largest count tested',limit)
    print('Initial histories',counts[0])
    print('Two-operation histories',counts[1])
    print('Distinct (H,N) pairs',len(seen))
    print('Repeated keys',sum(counts)-len(seen))


def short_all_depth():
    def stats(exps):
        b = len(exps)
        h = sum(exps)
        return b, h, b*sum(x*x for x in exps)-h*h

    def adjusted(triple, d):
        b, h, n = triple
        return b, h%b, n+2*d*b*b

    def ordinary_or_double(exps, s, d):
        # Each output is the list of exponents, retaining multiplicity.
        out = []
        for x in exps:
            j = x+s
            out.extend(range(2,j+1))
            out.append(j+1+d)
        return out

    starts = [ordinary_or_double([0],k,d) for k in range(2,33)
              for d in (0,1) if k>=2+d]
    initial = {stats(p)[::2] for p in starts}
    shallow = {adjusted(stats(p),d) for p in starts for d in (0,1)}
    visited = 0

    def visit(p,depth):
        nonlocal visited
        visited += 1
        b,h,n = stats(p)
        if depth>1:
            assert (b,n) not in initial
            for d in (0,1):
                assert adjusted((b,h,n),d) not in shallow
        for s in range((32-h)//b+1):
            for d in (0,1):
                if s>=d and (s!=1 or d):
                    q = ordinary_or_double(p,s,d)
                    assert len(q)==h+s*b
                    visit(q,depth+1)

    for p in starts:
        visit(p,1)
    print('All-depth paths through 32',visited)
    print('Deeper matches to initial (H,N) or adjusted parent records',0)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to preserve the checks.')
    check()
    short_all_depth()
