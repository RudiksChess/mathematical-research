"""Finite checks of the one-pair algebra and completion sizes. No dependencies."""
from itertools import product
from random import Random


def mul(a, b, m, n):
    return tuple(sum(a[i] * b[j-i] for i in range(j+1)) % m for j in range(n))


def inv(a, m):
    assert a[0] == 1
    c = [1]
    for j in range(1, len(a)):
        c.append(-sum(a[i] * c[j-i] for i in range(1, j+1)) % m)
    return tuple(c)


def lift(a, m):
    s = 0
    result = []
    for x in a[1:]:
        s = (s+x) % m
        result.append(s)
    return tuple(result)


def check(q, m, extra):
    # 1 + u^extra * z^(-extra) * q is the constant-one target.
    n = len(q)+extra+1
    z = (1,)*n
    zi = inv(z, m)
    zi2 = mul(zi, zi, m, n)
    qext = mul(q+(0,)*(n-len(q)), zi if extra == 1 else zi2, m, n)
    target = (1,)+(0,)*(extra-1)+qext[:n-extra]
    e = tuple(x if j%2 == 0 else 0 for j, x in enumerate(target))
    o = tuple(target[j+1] if j%2 == 0 and j+1 < n else 0 for j in range(n))
    c = mul(zi2, e, m, n-1)
    a = mul(zi2, (1,0)+mul(o, inv(e,m), m, n-2), m, n)
    assert c[0] == a[0] == 1
    if m%2 == 0:
        assert all(x%2 == 0 for x in c[1::2]+a[1::2])
    pair = mul(z, mul(z,z,m,n), m, n)
    result = mul(c, lift(mul(pair,a,m,n),m), m, n-1)
    assert result == target[:-1]
    for _ in range(extra):
        result = lift(result, m)
    assert result == q


def sizes(b, N, M):
    K = 3*b-4
    s = 2*b+2
    choices = []
    for D in [s, s+1]:
        A = N-D-K-2
        length = (b-1)*A+(b-2)*D+K
        if length%2 == 1:
            choices.append((D,A,length))
    assert len(choices) == 1
    D,A,length = choices[0]
    assert A >= 3 and A+D+K+2 == N
    W = N+D-K-b-4
    T = ((W-D*M)//2)*2
    assert T >= 2 and W-T-D*M in (0,1)
    assert b+2 + (b+1) + W == A+2*D+b+1
    lists = [A+D]*(b-2)+[A]
    lists = [x+1+x%2 for x in lists]
    spare = length-sum(lists)-(b-2)
    assert spare >= 0 and spare%2 == 0
    lists[0] += spare
    assert all(x >= 3 and x%2 == 1 for x in lists)
    assert A+2*D+b + (b-1)*K + length + b == b*N


def main():
    count = 0
    for m in range(2, 10):
        for n in range(1, 5):
            for q in product(range(m), repeat=n):
                for extra in (1,2):
                    check(q, m, extra)
                    count += 1
    print('exhaustive jet identities, moduli 2..9, degrees 0..3, both weights:', count)
    rng = Random(741)
    for _ in range(500):
        m = rng.randint(2, 2000)
        q = tuple(rng.randrange(m) for _ in range(rng.randint(1, 50)))
        for extra in (1,2):
            check(q, m, extra)
    print('seeded jet identities through degree 49:', 1000)
    count = 0
    for b in range(2, 101):
        for M in [2,3,8,15,40,101]:
            for delta in range(10):
                sizes(b, (2*b+3)*M+4*b+5+delta, M)
                count += 1
    print('weight and completion checks, multiplicities 2..100:', count)


if __name__ == '__main__':
    main()
