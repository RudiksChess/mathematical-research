"""Tests for two-pairs.md. Standard library only."""
from functools import lru_cache
from itertools import permutations, product
from random import Random

if not __debug__:
    raise SystemExit('Run with assertions enabled')


@lru_cache(None)
def count(w, hare):
    if not w:
        return 1
    x = max(w)
    if x != w[-1]:
        return 0
    return sum(count(w[:j], hare) * count(w[j:-1], hare)
               for j in range(len(w))
               if x not in (w[:j] if hare else w[j:-1]))


@lru_cache(None)
def weak(w, j, hare):
    if not j:
        return count(w, hare)
    return sum(count(w[:i], hare)*weak(w[i:], j-1, hare)
               for i in range(len(w)+1))


def system(m, n):
    def add(a, b):
        return tuple((x+y) % m for x,y in zip(a,b))

    def sub(a, b):
        return tuple((x-y) % m for x,y in zip(a,b))

    def mul(a, *args):
        for b in args:
            a = tuple(sum(a[i]*b[j-i] for i in range(j+1)) % m
                      for j in range(n))
        return a

    def inv(a):
        assert a[0] == 1
        c = [1]
        for j in range(1, n):
            c.append(-sum(a[i]*c[j-i] for i in range(1,j+1)) % m)
        return tuple(c)

    def shift(a):
        return a[1:]+(0,)

    def lift(a):
        return mul(z, shift(a))

    one = (1,)+(0,)*(n-1)
    u = (0,)+one[:-1]
    v = (0,)+u[:-1]
    z = (1,)*n
    iz = sub(one,u)

    def xx(a):
        j = shift(a)
        return mul(z,z,j), add(mul(z,shift(j)),mul(u,z,z,j))

    def yby(t,h,b):
        return mul(lift(t),b), mul(lift(h),(0,)+b[1:])

    def split(q):
        e = tuple(x if i%2 == 0 else 0 for i,x in enumerate(q))
        o = shift(sub(q,e))
        return e,o

    def pre(q, c):
        return add((c,)+one[1:],mul(u,iz,q))

    def solve(t,h,r):
        k = len(t)-1
        t += (0,)*(n-len(t))
        h += (0,)*(n-len(h))
        target = t[:k+1],h[:k+1]
        if r == 1:
            t,h = pre(t,1),pre(h,0)
            p = sub(t,h)
            a,b = pre(p,1),mul(t, inv(p))
            t,h = yby(a,a,b)
        else:
            # Replace free initial coefficients, preserving L^r by
            # triangular back-substitution for all remaining positions.
            def extend(q, prefix):
                out = list(prefix[:r]) + [0]*(n-r)
                for i,c in enumerate(q[:k+1]):
                    cur = tuple(out)
                    for _ in range(r):
                        cur = lift(cur)
                    out[i+r] = (c-cur[i]) % m
                return tuple(out)
            base = mul(z,z,add(one,u))
            t = extend(target[0],base)
            h = extend(target[1],mul(v,base))
            e,o = split(mul(iz,iz,t))
            f,g = split(mul(iz,iz,shift(shift(h))))
            assert e[0] == o[0] == f[0] == g[0] == 1
            U = add(one,mul(v,o,inv(e)))
            b = inv(sub(one,mul(v,g,inv(o))))
            d = mul(e,inv(b))
            w = mul(b,g,inv(o))
            V = sub(mul(f,inv(mul(w,d))),one)
            c = sub(mul(iz,iz,U),mul(v,V))
            a = mul(u,iz,U,inv(c))
            if m%2 == 0:
                assert all(x%2 == 0 for x in b[1::2]+c[1::2]+d[1::2])
                assert a[0] == 0
                assert all((x-y)%2 == 0 for x,y in zip(a[1::2],a[2::2]))
            t,h = xx(a)
            t,h = yby(mul(t,c),mul(h,c),b)
            t,h = mul(t,d),mul(h,d)
        for _ in range(r):
            t,h = lift(t),lift(h)
        assert (t[:k+1],h[:k+1]) == target

    return xx,yby,solve


def jets(w, n):
    return tuple(tuple(weak(w, j, hare) for j in range(n)) for hare in (False,True))


def direct():
    n = 8
    xx,yby,_ = system(10**30,n)
    c1 = c2 = 0
    for size in range(1,6):
        for a in permutations(range(size)):
            x = size
            assert tuple(g[:-2] for g in xx(jets(a,n)[0])) == jets(a+(x,x),n-2)
            c1 += 1
            for w in (a,a+(x,x)):
                y = size+4
                for b in ((size+1,), (size+1,size+2), (size+2,size+1)):
                    assert tuple(g[:-1] for g in yby(*jets(w,n),jets(b,n)[0])) == jets(w+(y,)+b+(y,),n-1)
                    c2 += 1
    print('inverse checks of (1), (2):', c1, c2)
    weak.cache_clear()
    count.cache_clear()
    total = 0
    for n in range(2,8):
        for repeat in range(n-1):
            for w in set(permutations(tuple(range(n-1))+(repeat,))):
                t,h = jets(w,n)
                d = [(x-y)%2 for x,y in zip(h,t)]
                if n%2:
                    assert not any(d[1::2])
                else:
                    assert d[0] == 0
                    assert all(x==y for x,y in zip(d[1::2],d[2::2]))
                total += 1
            weak.cache_clear()
            count.cache_clear()
    print('one-double parity checks at lengths 2..7:',total)


def main():
    direct()
    num = 0
    for m,k in [(2,2),(3,1),(4,1),(6,0)]:
        solve = system(m,k+9)[2]
        for pair in product(range(m), repeat=2*(k+1)):
            for r in ((1,4,5) if m%2 else (4,5)):
                solve(pair[:k+1],pair[k+1:],r)
                num += 1
    print('exhaustive jet checks at (m,k)=(2,2),(3,1),(4,1),(6,0):',num)
    rng = Random(613)
    num = 0
    for _ in range(240):
        m = rng.choice([2,3,4,5,6,7,8,9,12,15,25,49,60,125,1225])
        k = rng.randint(0,15)
        t,h = (tuple(rng.randrange(m) for _ in range(k+1)) for _ in range(2))
        solve = system(m,k+9)[2]
        for r in ((1,4,5) if m%2 else (4,5)):
            solve(t,h,r)
            num += 1
    print('seeded checks, degrees 0..15:',num)


if __name__=='__main__':
    main()
