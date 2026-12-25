"""Algebra checks for the linear-length proof. Python 3.9+.

The bounded-degree lemma supplies the input permutations in the proof. Here we
test the stronger algebraic statements for synthetic monic polynomials with the
required initial coefficients, rather than assuming a particular realization
of their higher coefficients. Separate checks test reflection and the power
used to separate prime-power components.
"""
from collections import Counter
from math import comb
from random import Random


if not __debug__:
    raise SystemExit("Assertions required")


def mul(a, b, m, n=None):
    if n is None:
        n = len(a)+len(b)-1
    out = [0]*n
    for i, c in enumerate(a[:n]):
        if c:
            for j, d in enumerate(b[:n-i]):
                out[i+j] += c*d
    return [x % m for x in out]


def power(a, e, m, n):
    out = [1]
    while e:
        if e % 2:
            out = mul(out, a, m, n)
        a = mul(a, a, m, n)
        e //= 2
    return out


def xp(a, m, n=None):
    if n is None:
        n = a+1
    return [comb(a, i) % m for i in range(n)]


def quotient(a, b, m, n):
    assert b[0] == 1
    out = []
    for i in range(n):
        c = a[i] if i < len(a) else 0
        out.append((c-sum(x*y for x, y in zip(reversed(out), b[1:]))) % m)
    return out


def lift(a, m):
    return mul(a, [1, 2, 1], m)[1:]


def reflect():
    rng = Random(215)
    for _ in range(240):
        m, q = rng.randrange(2, 67), rng.randrange(1, 32)
        a = [rng.randrange(m) for _ in range(23)]+[1]
        prod = mul(xp(2*q, m), a, m)
        for i in range(q):
            a = lift(a, m)
        for i, c in enumerate(a):
            assert c == (prod[q+i]-(prod[q-2-i] if i+2 <= q else 0)) % m
    print("Reflection checked directly on 240 polynomial inputs")


def pow_above(p, n):
    w = 1
    while w <= n:
        w *= p
    return w


def crt(x, y, r, s):
    return x+r*((y-x)*pow(r, -1, s) % s)


def seed(p, e, m):
    r = p**e
    s = m//r
    B = 4*p**(e-1)
    # Direct binomial powering with a nonconstant term immediately past B.
    w = pow_above(p, 18)
    q = 2*w+6
    k = 7
    a = [crt(int(i == 0), int(i == 2), r, s) for i in range(B+1)]
    a.extend([2, 1])
    expansion = power(a, w, m, q+k+1)
    assert [x % r for x in expansion] == [1]+[0]*(q+k)
    assert all(x % s == 0 for x in expansion[:2*w])
    assert (expansion[2*w]-1) % s == 0
    exponent = 2*m*pow_above(p, q+k)
    assert xp(exponent, r, q+k+1) == [1]+[0]*(q+k)


def stream(m, p, e, k, seed_value):
    rng = Random(seed_value)
    r, s = p**e, m//p**e
    D = 8
    d = D+2
    b0 = 2*k+2*d+4
    h = b0+k+1
    size = h
    # Fewer than m-1 copies suffice since the target component has size r.
    count = r-1
    S = count*(k+1)
    starts = []
    initial = []
    for i in range(d*count):
        n = b0+i//count-d
        if n % 2:
            a = [crt(2, 0, r, s), 1]+[rng.randrange(m) for _ in range(n-2)]+[1]
            if m % 2 == 0:
                for j in range(2, n, 2):
                    a[j] -= a[j] % 2
        else:
            a = xp(n, m)
        starts.append(a)
        initial.append(a[::-1])
    E = {}
    for x in (range(0, r, 2) if p == 2 else [0]):
        for y in range(r):
            low = [crt(v, int(j == 2), r, s)
                   for j, v in enumerate([1, x, y, 0])]
            Q = quotient(low, [1, 2, 1], m, 4)
            Q += [rng.randrange(m), 2, 1]
            E[x, y] = mul(Q, [1, 2, 1], m)
            assert E[x, y][:4] == low
    I = sum((len(a)-1) % 2 for a in starts)
    v = I+2*S*(len(E)-1)
    N = (sum(len(a)-1+2*h for a in starts)
         +2*(len(starts)-1)+S*(D*len(E)+4))
    w = pow_above(p, N+v+k+10)
    q = v+2*w
    extra = q+b0-2-N
    assert extra > 0 and extra % 2 == 0
    # Fixed baseline times corrections, truncated in reversed coordinates.
    padding = 2*h*len(starts)+2*(len(starts)-1)+extra
    out = xp(padding+6*S, m, size)
    for a in initial:
        out = mul(out, a, m, size)
    for z in E.values():
        out = mul(out, power(z[::-1], S, m, size), m, size)
    target = [rng.randrange(r) for _ in range(k+1)]
    if p == 2:
        for j in range(1, k+1, 2):
            target[j] -= target[j] % 2
    copies = Counter()
    lifts = 0
    for j in range(k+1):
        b = b0+j
        change = (target[j]-out[b0-2-j]+out[b]) % r
        n_on = next(i for i in range(r) if i*(1+b % 2) % r == change)
        for t in range(count):
            idx = (j % d)*count+t
            a = starts[idx]
            assert len(a)-1+d == b
            assert a[0] % r == (1+b % 2) % r
            if p == 2 and b % 2:
                assert a[1] % 2
                y = (1-a[3]) % 2
                x = (-(a[2]+2*y+4*a[1]+8)*pow(a[1]+8, -1, r)) % r
            else:
                x = 0
                y = (-(a[2]+4*a[1]+4*a[0])*pow(a[0], -1, r)) % r
            copies[x, y] += 1
            z = E[x, y]
            R = mul(a, z, m)
            if t < n_on:
                lifts += 1
                new = lift(lift(R, m), m)
                ref = mul(R, xp(4, m), m)
                assert all((new[i]-ref[i+2]) % s == 0 for i in range(len(new)))
                delta = quotient(new[::-1], ref[::-1], m, size)
                assert delta[:b] == [1]+[0]*(b-1)
                assert delta[b] == (-R[0]) % m
                out = mul(out, delta, m, size)
            else:
                new = mul(R, xp(2, m), m)
            assert new[0] % r == a[0] % r
            if b % 2 and p == 2:
                assert new[1] % 2
            starts[idx] = new
        assert (out[b0-2-j]-out[b]) % r == target[j]
    # Independent reassembly from the actual stream states and leftover counts.
    check = xp(padding+4*(S-lifts)+2*lifts, m, size)
    for a in starts:
        check = mul(check, a[::-1], m, size)
    for key, z in E.items():
        check = mul(check, power(z[::-1], S-copies[key], m, size), m, size)
    assert check == out
    assert [(out[b0-2-j]-out[b0+j]) % r for j in range(k+1)] == target


if __name__ == "__main__":
    reflect()
    for m, p, e in [(2, 2, 1), (3, 3, 1), (4, 2, 2), (6, 2, 1), (6, 3, 1),
                    (12, 2, 2), (12, 3, 1), (24, 2, 3), (30, 5, 1), (45, 3, 2)]:
        seed(p, e, m)
        for k in (0, 3, 13):
            stream(m, p, e, k, 708+k)
        print("Modulus", m, "component", p**e, "power isolation and block degrees 0, 3, 13 checked")
