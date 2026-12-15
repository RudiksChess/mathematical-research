"""Finite tests for pairs.md. Requires the neighboring rectangle.py."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from rectangle import binary, constants, count, lift, prime, shared, tight, wrap


def coefficients(factors):
    b, D, E = 1, 0, 0
    for j in factors:
        assert gcd(j, b) == 1
        d, e, _ = constants(j)
        b, D, E = j*b, j*D+b*d, j*E+D*d+b*e
    K = E-Fraction(D*(D+b), 2*b)
    assert K.denominator == b and gcd(b, D) == 1
    assert all((4*D-b//j) % j == 0 for j in factors)
    assert 96*K/b == sum(j*j+2-Fraction(3, j*j) for j in factors)
    if len(factors) == 2:
        u, v = factors
        assert (4*D-u-v) % b == 0
        assert 96*K/b == (u*u+v*v)*(1-Fraction(3, b*b))+4
    return b, D, E, K


def check_word(factors):
    b, D, E, K = coefficients(factors)
    w = ()
    for j in factors:
        piece = lift(wrap((1, 2), (j+1)//2-3))
        if w:
            piece = lift(tuple(x+max(w) for x in piece)+w)
        w = piece
    for hare in (True, False):
        assert (count(w, hare), binary(w, hare), binary(lift(w), hare)-D) == (b, D, E)

    def F(x):
        val = Fraction(x*x+3*b*x, 2*b)+K
        assert val.denominator == 1
        return int(val)

    h = next(x for x in range(D+2*b, D+500*b, b) if prime(x))
    ell = next(x for x in range(h+2*b, h+500*b, 2*b) if prime(x))
    assert (F(ell+2*b)-F(ell)) % 2 == 1
    q = shared(lift(wrap(w, (h-D)//b)), (ell-h)//(2*b))
    dq = F(h)+h*((ell-h)//b)
    assert len(q) == len(w)+1+(ell-D)//b
    assert (count(q, True), binary(q, True)) == (h, dq)
    assert (count(q, False), binary(q, False)) == (ell, F(ell))

    # Use a=s=c=2, so P=12 and the lower tight block is a singleton.
    n, m = 2*dq+9*h, F(ell)+2*ell
    assert n % 2 and (b*n-2*int(b*K)) % h == (b*m-int(b*K)) % ell == 0
    v = lift(q+(0, q[-1]))
    u = lift(v+(-1,))
    singles = sorted(x for x, j in Counter(u).items() if j == 1)
    if len(singles) % 2 == 0:
        singles = [-2, -2]+singles
    x = max(u)+1
    z = (x,)+u+(x,)+tight(singles)+(x+1, x+1)
    assert set(Counter(z).values()) == {2}
    assert count(z, True) == n and count(z, False) == m
    count.cache_clear()
    print(factors, 'h', h, 'ell', ell, 'H', n, 'T', m, 'length', len(z))


def test():
    offsets = set()
    for u, v in combinations(range(9, 152, 2), 2):
        if gcd(u, v) != 1:
            continue
        _, _, _, K = coefficients((u, v))
        assert K not in offsets
        offsets.add(K)
    print(len(offsets), 'distinct pair offsets')
    for factors in ((9, 11), (11, 15), (9, 11, 13), (9, 11, 13, 17)):
        check_word(factors)


if __name__ == '__main__':
    test()
