"""Run from the checkout with python3 -B middle.py. Standard library only."""
from itertools import product
from math import comb, prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / 'literature'))
from check_frontiers import nonempty_record, joined_record

A, B = [nonempty_record(w, 2) for w in ('221121333', '212211333')]
S = (1, 2, 1)
kernel = (1, 4, 7, 7, 4, 1)
comm = (310,1486,4004,7632,10867,11879,10078,6623,3322,1233,320,52,4)


def mul(a, b, precision):
    out = [0] * min(precision, len(a)+len(b)-1)
    for i, x in enumerate(a[:len(out)]):
        for j, y in enumerate(b[:len(out)-i]):
            out[i+j] += x*y
    return out


def join(u, v, cap=1000, copies=3):
    m = kernel if copies == 3 else (1,3,4,3,1)
    g = mul(u, v, cap+1)
    y = mul(g, m, cap+1)
    if copies == 3:
        y[1] -= g[0]
    return tuple(y[1:])


def comb_record(bits):
    u = S
    for v in bits:
        u = join(u, v)
    return u


def probe(primes, n):
    # Only low coefficients needed. At each inverse shift allocate one extra.
    k = n+4
    def single(u,v):
        return mul(mul(u,v,k),S,k)
    base = None
    for p in primes:
        j = (p-5)//4
        v = mul([2,1], [comb(2*j,a) for a in range(min(k+1,2*j+1))], k+1)
        f = mul(S,v,k+1)[1:]
        assert f[0] == p and (4*f[1]-1)%p == 0
        base = f if base is None else single(base,f)
    # N=2(L+2). Extra singletons add two letters per step.
    length = sum((p+1)//2 for p in primes)+len(primes)-1
    def padded(delta):
        b = base
        if delta%2:
            b = single(b,[2,1])
            delta -= 3
        assert delta>=0 and delta%2==0
        factor = [comb(delta,i) for i in range(min(k,delta+1))]
        return mul(b,factor,k)
    p1,p2,p3 = padded(length+5),padded(length+4),padded(2)
    branch1 = join(p1,p2,k-1)
    branch2 = join(p3,p3,k-1,2)
    v = join(branch1, branch2,k-2)
    assert all(v[0]%p == 0 and v[1]%p != 0 for p in primes)
    return v


def main():
    for u,v in product([A,B,S],repeat=2):
        assert join(u,v)==joined_record(u,v,2)
        assert join(S,S,copies=2)==nonempty_record('22211133',2)
        x,y = join(join(u,A),B),join(join(u,B),A)
        assert [a-b for a,b in zip(x,y)]==[u[0]*c for c in comm]+[0]*(len(x)-len(comm))
    for r in range(1,9):
        records = [comb_record(bits) for bits in product([A,B],repeat=r)]
        assert len(set(records))==2**r
        print(r,len(records),len({u[0] for u in records}))
    n = 27
    primes = [p for p in range(n+1,10*n+1) if p%4==1 and
              all(p%j for j in range(2,p))]
    assert prod(primes)>8**n
    v = probe(primes,n)
    scalar = []
    for bits in product([A,B],repeat=2):
        u = comb_record(bits)
        for j in range(n,0,-1):
            u = join(u,v,j)
        scalar.append(u[0])
    assert len(set(scalar))==4
    print("Probe primes",len(primes),"distinct scalar outputs",len(set(scalar)))


if __name__ == '__main__':
    main()
