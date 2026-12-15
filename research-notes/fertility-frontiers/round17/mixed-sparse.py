"""Exact sparse-catalogue checks. Python 3.9+, standard library only."""

from collections import Counter
from fractions import Fraction
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import comb, factorial
from pathlib import Path

source = Path(__file__).resolve().parents[1] / "round7" / "mixed.py"
spec = spec_from_file_location("mixed7", source)
ref = module_from_spec(spec)
spec.loader.exec_module(ref)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def divide(a, b):
    assert b[-1] == 1
    r = list(a)
    q = [0] * (len(a) + 1 - len(b))
    for i in reversed(range(len(q))):
        q[i] = r[i + len(b) - 1]
        for j, x in enumerate(b):
            r[i + j] -= q[i] * x
    return None if any(r) else trim(q)


@cache
def cyclo(i):
    p = (-1,) + (0,) * (i - 1) + (1,)
    for j in range(1, i):
        if i % j == 0:
            p = divide(p, cyclo(j))
            assert p is not None
    return p


def transform(p):
    h = len(p) - 1
    return trim(
        sum(p[i] * comb(h - i, j - i) for i in range(j + 1)) for j in range(h + 1)
    )


def strip(p, cap):
    w = transform(p)
    assert len(w) == len(p) and w[-1] == 1
    for i in range(2, cap + 2):
        while (q := divide(w, cyclo(i))) is not None:
            w = q
    return w


def stops(cap, max_n):
    entries = set()
    for length in range(1, 2 * max_n - 2):
        for width in range(1, length + 1):
            for u in product(range(width), repeat=length):
                mult = Counter(u)
                if len(mult) != width or max(mult.values()) > cap:
                    continue
                score = ref.score(u, dict.fromkeys(u, "HH"), 0)
                for c in range(1, min(cap + 1, max_n)):
                    if not score(c - 1) or score(c) > max_n:
                        continue
                    v = u + (width,) * c
                    series = ref.score(v, dict.fromkeys(v, "HH"), 0)
                    s = len(v)
                    p = trim(
                        sum(
                            (-1) ** j * comb(s + 1, j) * series(i - j)
                            for j in range(i + 1)
                        )
                        for i in range(s + 1)
                    )
                    assert len(p) <= s and p[0] == score(c) and sum(p) == 1
                    entries.add(p)
    return entries


def catalogue(entries, n):
    if n == 1:
        return {(1,)}
    return {
        mul(p, q)
        for p in entries
        if n % p[0] == 0
        for q in catalogue(entries, n // p[0])
    }


def logder(p, bound):
    # Coefficients of w P'/P up to and including w^bound.
    a = [Fraction(0)]
    for j in range(1, bound + 1):
        x = j * p[j] if j < len(p) else 0
        for i in range(1, min(len(p), j + 1)):
            x -= p[i] * a[j - i]
        a.append(Fraction(x, p[0]))
    return a


def match(p, q, cap, d):
    # Equalize degrees by multiplying by powers of 1+w.
    b = max(len(p), len(q))
    w1 = logder(transform(p + (0,) * (b - len(p))), d)
    w2 = logder(transform(q + (0,) * (b - len(q))), d)
    delta = [x - y for x, y in zip(w1, w2)]
    c = []
    for i in range(1, cap + 1):
        a = delta[i] / i
        if a.denominator != 1:
            return None
        c.append(int(a))
        # E_i = (1 - w^(i+1))/(1 - w^i).
        for j in range(i, d + 1, i):
            delta[j] -= a * i
        for j in range(i + 1, d + 1, i + 1):
            delta[j] += a * (i + 1)
    return tuple(c) if not any(delta) else None


def main():
    tested = 0
    for cap in (2, 3, 4):
        entries = stops(cap, 4)
        for n in range(1, 5):
            cat = catalogue(entries, n)
            d = 6 * n + 1 + (cap + 1) * (cap + 2) // 2
            classes = {strip(p, cap) for p in cat}
            for p, q in product(cat, repeat=2):
                c = match(p, q, cap, d)
                assert (c is not None) == (strip(p, cap) == strip(q, cap))
                if c is not None:
                    assert sum(c) == 0
                tested += 1
            leading = Fraction(2 * len(classes), factorial(cap) * factorial(cap + 1))
            print(f"M={cap} n={n} entries={len(cat)} J={len(classes)} g*C={leading}")
    print("Ordered catalogue pairs tested:", tested)

    # Nontrivial algebraic controls. H_i = E_i/E_1 has polynomial numerator
    # and denominator in t of equal value at t=1, with constant term 1.
    for cap in range(2, 13):

        def binomial(j):
            return trim((-1) ** i * comb(j, i) - (i == j) for i in range(j + 1))

        a = mul((2, -3), binomial(cap + 1))
        b = mul((2, -3), binomial(cap))
        assert strip(a, cap) == strip(b, cap)
        assert strip(a, cap - 1) != strip(b, cap - 1)
        assert match(a, b, cap, 3 * cap + 10) == (-1,) + (0,) * (cap - 2) + (1,)
    print("Nontrivial algebraic translations tested:", 11)


if __name__ == "__main__":
    main()
