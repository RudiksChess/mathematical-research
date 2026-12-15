"""Double-occurrence diagonal witnesses. Python 3.9+, with progression.py.

Run without arguments for examples and checks. Supply N h ell for one
instance meeting the divisibility, parity and size conditions of unified.md.
"""
import argparse
from collections import Counter
from math import isqrt
from progression import binary, count, forward, inverse, tight


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def parameters(n, h, ell):
    if n <= 0:
        raise ValueError("N must be positive")
    a = 2 * (n & -n)
    residue = 3 if a == 2 else 1
    if not (prime(h) and h >= (11 if a == 2 else 5)
            and prime(ell) and ell > a*h
            and h % 4 == ell % 4 == residue):
        raise ValueError("inadmissible auxiliary primes for this valuation")
    if (4*n - a) % h or (4*n - 1) % ell:
        raise ValueError("the two divisibility conditions do not hold")
    d0, d = (h+1)//2, (ell+1)//2
    s, r = divmod(n - ((d+1)**2 - 2), ell)
    assert r == 0 and s % 2 == 0
    dp = a*(a+3)//2 + a*(s-a)
    dq = (d0+1)**2 - 2 + h*(d-d0)
    c, r = divmod(n - a*dq - h*dp, a*h)
    assert r == 0
    if s < a or c < 2:
        raise ValueError("N is too small for this choice of primes")
    return a, d0, d, s, dp, dq, c


def shared(w, times):
    for _ in range(times):
        v = max(w)
        w = (v,) + w + (v+1,)
    return w


def build(n, h, ell):
    """Return P,Q,V,L,U,C,Z, with the shared terminal maximum in P,Q."""
    a, d0, d, s, _, _, c = parameters(n, h, ell)
    p = shared(tight(list(range(1, a))) + (a,), (s-a)//2)
    q = (1, 2)
    if d0 % 2 == 0:
        q = (3, 3) + q + (4,)
    for _ in range((d0-1-len(q))//2):
        top = max(q)
        q = (top+1,) + q + (top+2,)
    q = shared(q + (max(q)+1,), (d-d0)//2)
    # Relabel the copies of the two terminal maxima to the same value.
    p = tuple(x + max(q) for x in p)
    q = q[:-1] + p[-1:]
    v = q + p + (max(p)+1,)
    low = list(range(1-c, 0))
    if len(low) % 2 == 0:
        low[0] = low[1]
    low = tight(low)
    u = v + low + (max(v)+1,)
    missing = sorted(x for x, k in Counter(u).items() if k == 1)
    if len(missing) % 2 == 0:
        missing = [min(u)-1]*2 + missing
    completion = tight(missing)
    x = max(u)+1
    word = (x,) + u + (x,) + completion + (x+1, x+1)
    assert set(Counter(word).values()) == {2}
    assert 2*a*h*len(word) <= 4*n + a*h*(h + 2*a + 6)
    return p, q, v, low, u, completion, word


def check(n, h, ell, enumerate_inputs=False):
    a, _, d, s, dp, dq, c = parameters(n, h, ell)
    p, q, v, low, u, completion, word = build(n, h, ell)
    assert (len(p), len(q), len(low)) == (s, d, c-1)
    assert (count(p, True), binary(p, True)) == (a, dp)
    assert (count(p[:-1], False), binary(p[:-1], False)) == (1, s)
    assert (count(q, True), binary(q, True)) == (h, dq)
    assert (count(q, False), binary(q, False)) == (ell, (d+1)**2-2)
    assert (count(v, True), binary(v, True), count(v, False)) == (a*h, a*dq+h*dp, n)
    assert (count(u, True), binary(u, True), count(u, False)) == (a*h, n, n)
    for hare in (True, False):
        for w in (low, completion):
            assert (count(w, hare), binary(w, hare)) == (1, len(w)+1)
        assert count(word, hare) == n
        if enumerate_inputs:
            inputs = list(inverse(word, hare))
            assert len(inputs) == len(set(inputs)) == n
            assert all(forward(x, hare) == word for x in inputs)
    count.cache_clear()
    print(f"N={n} a={a} h={h} ell={ell} s={s} length={len(word)}",
          "forward verified" if enumerate_inputs else "count verified")
    return word


def test():
    for n, h, ell in [(646, 5, 41), (3914, 13, 101), (2767, 11, 31),
                      (2591, 11, 43), (5852, 5, 89), (6337, 19, 71),
                      (23304, 5, 181)]:
        check(n, h, ell, n in (646, 2767))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", nargs="*", type=int, metavar="N_h_ell")
    parser.add_argument("--enumerate", action="store_true", help="check each preimage by forward simulation")
    args = parser.parse_args()
    if not args.values:
        test()
    elif len(args.values) != 3:
        parser.error("provide N h ell or no arguments")
    else:
        try:
            ans = check(*args.values, enumerate_inputs=args.enumerate)
        except ValueError as error:
            parser.error(str(error))
        # Order-preserving compression to a positive contiguous alphabet.
        ranks = {x:i for i, x in enumerate(sorted(set(ans)), start=1)}
        print(*(ranks[x] for x in ans))
