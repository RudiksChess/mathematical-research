"""Finite checks for ledger.md. Uses Python 3.9+ standard library only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, gcd


def cumulants(exps, order):
    moments = [Q(sum(i**j for i in exps), len(exps)) for j in range(order+1)]
    values = [0]
    for j in range(1, order+1):
        c = moments[j] - sum(comb(j-1, i-1)*values[i]*moments[j-i]
                             for i in range(1, j))
        assert (c * len(exps)**j).denominator == 1
        values.append(c)
    return tuple(values[1:])


def ordinary(parent):
    return tuple(v for z in parent for v in range(2, z+2))


def frac(x):
    return x % 1


def centered(parent, m, j):
    return sum((z-m)**j for z in parent) - len(parent)*(-m)**j


def main():
    r, k = 3, 4
    by_count = defaultdict(list)
    for b in range(1, 7):
        for rest in combinations_with_replacement(range(r+1), b-1):
            for s in range(r, 23):
                parent = tuple(v+s for v in (0, *rest))
                out = ordinary(parent)
                a = sum(parent)
                assert a == len(out)
                cs = cumulants(out, k)
                m = Q(a, b)
                var = sum((z-m)**2 for z in parent)/b
                assert 2*cs[0]-3 == m+var/m
                by_count[a].append((parent, cs))
    affine = [0,0,0]
    sparse = {}
    checks = 0
    for a, rows in by_count.items():
        for p, cs in rows:
            j, d = min(p), max(p)-min(p)
            if d == 0:
                continue
            r0 = (2*sum(ordinary(p))) % a
            i = sum(z*z for z in p)//a-j
            e = sum((z-j)*(j+d-z) for z in p)
            v = a*i+r0+e
            assert 0 <= i < d and 0 < v <= a*d
            assert v == (j+d)*(a-len(p)*j)
            assert cs[0] == Q(j+i+3,2) + Q(r0,2*a)
            # For the last trial f has the additional root a/b-j-d and
            # b f(j) = u j + v0 forces the resultant to vanish.
            b = len(p)
            root_slope = (a-b*j)*(b*(j+d)-a)
            for Q0, A0 in ((1,0),(2,3),(1,-j*(j+d)),(b*b,root_slope)):
                C0 = Q0*e-A0*len(p)
                u, v0 = Q0*a, Q0*a*(d-i)-Q0*r0-C0
                f = Q0*j*(j+d)+A0
                K = Q0*v0**2-Q0*d*u*v0+A0*u**2
                assert f*len(p)==u*j+v0
                assert K == u**2*f-Q0*(u*j+v0)*(u*(j+d)-v0)
                if not f:
                    affine[0] += 1
                    assert u*j+v0 == 0
                elif K:
                    affine[1] += 1
                    assert K % f == 0
                else:
                    affine[2] += 1
                    assert u**2 == Q0*len(p)*(u*(j+d)-v0)
            if e == 0:
                key = a,r0,i,d,j+d
                assert key not in sparse
                sparse[key] = p
            checks += 1
    if not affine[2]:
        raise AssertionError("missing nontrivial zero resultant")
    print('Affine cases (zero f, nonzero resultant, zero resultant)',affine)
    print('Endpoint factorizations',checks,'two-point recoveries',len(sparse))
    pairs = [0]*(k+1)
    different_mean = []
    for a, rows in by_count.items():
        for (p, f), (q, g) in combinations(rows, 2):
            if f[0] != g[0]:
                if all(frac(x) == frac(y) for x, y in zip(f, g)):
                    different_mean.append((a, p, q, f[0], g[0]))
                continue
            m = max(Q(a, len(p)), Q(a, len(q)))
            for j in range(2, k+1):
                pairs[j] += 1
                diff = f[j-1] - g[j-1]
                assert centered(p, m, j) == centered(q, m, j)
                assert centered(p, m, j+1)-centered(q, m, j+1) == (j+1)*a*diff
                assert (j+1)*abs(diff) <= 5*(2*r)**j
                if diff:
                    break
    print('Ordinary lifts checked',sum(map(len, by_count.values())))
    print('Pairs with matching lower cumulants, orders 2 to 4',pairs[2:])
    print('Pairs with equal fractional cumulants through 4, different means',
          len(different_mean))
    if different_mean:
        print('Example', different_mean[0])

    # Split a finite difference into its even and odd terms, which gives
    # equal power sums up through order j and a mismatch at order j+1.
    for j in range(2, 8):
        m = 2*j+3
        p, q = (tuple(m+i for i in range(parity, j+2, 2)
                      for _ in range(comb(j+1,i))) for parity in (0,1))
        a = sum(p)
        assert a == sum(q)
        f, g = cumulants(ordinary(p), j), cumulants(ordinary(q), j)
        diff = f[-1]-g[-1]
        assert f[:-1] == g[:-1] and diff
        assert centered(p, m, j+1)-centered(q, m, j+1) == (j+1)*a*diff
        assert (j+1)*abs(diff) <= 5*(2*(j+1))**j
    print('Finite differences checked at every order from 2 through 7')
    tests = 0
    for a, b in combinations(sorted(by_count), 2):
        if gcd(a,b) != 1:
            continue
        for j, (f, g) in enumerate(zip(by_count[a][-1][1], by_count[b][-1][1]), 1):
            scaled = (f+g)*(a*b)**j
            assert scaled.denominator == 1
            z = scaled.numerator * pow(b**j, -1, a**j) % (a**j)
            assert Q(z, a**j) == frac(f)
            tests += 1
    print('Cumulant CRT checks',tests)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
