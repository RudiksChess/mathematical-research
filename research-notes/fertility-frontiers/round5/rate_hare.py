"""Finite checks of RATE_HARE.md. Standard library, Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, gcd, comb, prod


def shifts(m):
    b = [i*factorial(m) for i in range(1, m+1)]
    c = [prod(y-x for y in b if y != x) for x in b]
    period = 2*factorial(m)**m
    assert all(period % t == 0 for t in c)
    assert all(gcd(1+x, t) == 1 for x, t in zip(b, c))
    return b, c, period


def progression(m):
    b, c, period = shifts(m)
    start = 10**9
    scale = 10*m*(1+period*start)
    f = scale**(m+1) + 123456789
    u = [-f*pow(1+x, -1, abs(t)) % abs(t) for x, t in zip(b, c)]
    for trial in range(1, 2_000_001):
        x = 1+period*(start+trial)
        q = [x+y for y in b]
        s = []
        for v, t, w in zip(q, c, u):
            digit, rem = divmod(f+w*v, t)
            assert rem == 0
            digit %= v
            if not v < 12*digit < 3*v:
                break
            s.append(digit)
        else:
            assert (10*m*x)**(m+1) >= f >= (5*m*x)**(m+1)
            Q = prod(q)
            assert s == [f*pow(Q//v, -1, v) % v for v in q]
            assert all(3*digit+2 <= v for digit, v in zip(s, q))
            D = [v*(v+3)//2+digit for v, digit in zip(q, s)]
            linear = sum(t*(Q//v) for t, v in zip(D, q))
            B, rem = divmod(f-linear, Q)
            assert B >= 2 and rem == 0 and B*Q+linear == f
            print('dimension', m, 'target digits', len(str(f)), 'trials', trial)
            return
    raise AssertionError('finite search limit exhausted')


def derivatives():
    total = 0
    for m in range(2, 10):
        b, c, period = shifts(m)
        x = 1+period*10**60
        for r in range(m):
            # Lagrange weights with exactly r vanishing initial moments.
            h = [prod(j-i for j in range(r+1, m)) for i in range(m)]
            w = [Fraction(v, t) for v, t in zip(h, c)]
            moments = [sum(v*(-u)**p for v, u in zip(w, b)) for p in range(r+1)]
            assert not any(moments[:-1]) and moments[r]
            for j in range(1, 2*(m-r)+3):
                exact = sum(v/(x+u)**(j+1) for v, u in zip(w, b))
                main = comb(j+r, r)*moments[r]/x**(1+j+r)
                assert abs(exact/main-1) < Fraction(1, 10**30)
                total += 1
    print(total, 'exact rational checks of leading derivative terms')


def bilinear():
    # Frequencies in quarters give Gaussian integer phases. The computation
    # uses only integers, including the geometric sum majorants in (4).
    roots = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    total = 0
    for K, P, s in product((1, 2, 3), (2, 3, 4), (1, 2, 3)):
        orders = range(1, K+1)
        domain = range(1, P+1)
        multiplicity = Counter(tuple(sum(y**j for y in ys) for j in orders)
                               for ys in product(domain, repeat=s))
        J = sum(t*t for t in multiplicity.values())
        for h in product(range(4), repeat=K):
            phases = [roots[sum(t*(y*z)**j for j, t in enumerate(h, 1)) % 4]
                      for y, z in product(domain, repeat=2)]
            norm2 = sum(r for r, _ in phases)**2 + sum(i for _, i in phases)**2
            W = 1
            for j, t in enumerate(h, 1):
                X = s*P**j
                W *= sum((X, 2, 1, 2)[t*b % 4] for b in range(-X, X+1))
            assert norm2**(s*s) <= P**(4*s*s-4*s)*J**2*W
            total += 1
    print(total, 'exact checks of the bilinear inequality')


if __name__ == '__main__':
    for dim in range(2, 7):
        progression(dim)
    derivatives()
    bilinear()
