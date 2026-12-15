"""Finite checks of orders, capped frontiers and repair. Python 3.9+."""
import sys
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round8"))
from checks import balance, blocks, count, lifts, words
from tree import weak

totals = Counter()


@lru_cache(None)
def defect(w):
    if count(w, False):
        return 0
    return 1 + min(defect(w[i:]) for i in range(1, len(w)) if count(w[:i], False))


@lru_cache(None)
def cut(w, k):
    return tuple(weak(w, i) for i in range(k + 1))


def times(a, b):
    return tuple(sum(a[i] * b[j - i] for i in range(j + 1))
                 for j in range(min(len(a), len(b))))


def shift(a, n):
    if not n:
        return a
    s = [1]
    for i in range(1, len(a)):
        s.append(s[-1] * (n + i - 1) // i)
    return times(s, a)


def normalize(a):
    return shift(a, -(a[1] // a[0]))


def capped(w, cut_length, d, offset=0):
    # Return stopped intervals and the number of unstopped spares.
    if count(w, True) == 1:
        return [], 0
    a = w.count(w[-1])
    y = w[:-a]
    children = list(blocks(y, True))
    spare = len(children) <= a
    if spare and (not d or len(w) <= cut_length):
        return [(offset, offset+len(w))], 0
    intervals = []
    upper = int(spare)
    for i, j in children:
        pieces, n = capped(y[i:j], cut_length, d-spare, offset+i)
        intervals.extend(pieces)
        upper += n
    return intervals, upper


@lru_cache(None)
def factors(a):
    primes = []
    i = 2
    while i*i <= a:
        if a % i == 0:
            primes.append(i)
            while a % i == 0:
                a //= i
        i += 1
    if a > 1:
        primes.append(a)
    return primes


records = {}


def project(w):
    raw = cut(w, 4)
    b, D, E = raw[:3]
    if b < 2 or gcd(*raw[:4]) > 1:
        return
    # Test one admissible large shift and the next two.
    N = 2*b*E-D*(D+b)
    d = int(N == 0)
    N += 2*d*b*b
    x = max(10, b)
    s = x**6 // (2*b)
    n = 0
    while n < 3:
        s += 1
        a = D+s*b
        assert a <= x**6
        if any(a % p == 0 and b % p for p in factors(abs(N))):
            continue
        padded = shift(raw, s)
        if d:
            padded = times(padded, (1, 0, 1, 1, 1))
        child = shift(padded[1:], 1)
        assert child[0] == a and 2*b*child[1] == a*a+3*b*a+N
        assert gcd(*child[:3]) == 1
        key = (d, normalize(child))
        assert records.setdefault(key, normalize(raw)) == normalize(raw)
        totals["projection checks"] += 1
        n += 1


def audit(w):
    H = count(w, True)
    if not H or not count(w, False) or gcd(H, weak(w, 1)) != 1:
        return
    totals["unit positive words"] += 1
    lifts_here = list(lifts(w))
    for d in range(3):
        k = 1 + 2*d
        for length in range(len(w) + 1):
            stops, upper = capped(w, length, d)
            outside = sum(not any(i <= a and b <= j for i, j in stops)
                          for a, b in lifts_here)
            qcount = Counter()
            E = 0
            for i, j in stops:
                v = w[i:j]
                e = defect(v)
                E += e
                inside = sum(i <= a and b <= j for a, b in lifts_here)
                assert inside >= balance(v)-1+e
                coeffs = cut(v, k)
                assert gcd(*coeffs) == 1
                qcount.update(factors(coeffs[0]))
                if e:
                    totals["nonpositive stops"] += 1
                if gcd(*coeffs[:2]) > 1:
                    totals["nonunit stops"] += 1
            assert max(qcount.values(), default=0) <= 1+2*upper
            assert E + outside <= len(stops) + upper
            totals["capped frontiers"] += 1


def tight(s):
    if s <= 3:
        return (1,)*(s-1)
    v = tight(s-2)
    return (max(v)+1,) + v + (max(v)+2,)


def prime_word(p):
    v = tight((p+1)//2 - 3)
    m = max(v)
    w = (m+1, m+2) + v + (m+3, m+4)
    assert count(w, True) == p and weak(w, 1) % p == pow(4, -1, p)
    assert count(w[:-1], False)
    return w


def attach(w, marker):
    # Ensure the two unique maxima coincide and all smaller labels are disjoint.
    m = max(w)
    fresh = m + max(marker)
    return (w[:-1] + (fresh,) + tuple(m+x for x in marker[:-1])
            + (fresh, fresh+1))


def repair(w):
    e = defect(w)
    b = count(w, True)
    assert b > 0
    data = cut(w, 4)
    v = (max(w)+1,) + w + (max(w)+2,)
    marker = (1, 0, 0, 0, 0)
    for i, p in enumerate((11, 13, 17, 19, 23)[:e]):
        helper = prime_word(p)
        v = attach(v, helper)
        marker = times(marker, cut(helper, 4))
        assert defect(v) == e-i-1
        assert cut(v, 4) == shift(times(data, marker), 2)
        assert normalize(cut(v, 4)) == normalize(times(data, marker))
        assert max(Counter(v).values()) <= 2
        totals["repair joins"] += 1
    assert count(v, False) > 0
    assert len(v) <= 8 * b * marker[0]
    totals["repaired words"] += 1


if __name__ == "__main__":
    for n in range(1, 9):
        for w in words(n):
            audit(w)
            if count(w, True) and count(w, False):
                project(w)
            if n <= 6 and count(w, True) and not count(w, False):
                repair(w)
        weak.cache_clear()
        cut.cache_clear()
        count.cache_clear()
        defect.cache_clear()
    w = (1,)
    for r in range(1, 6):
        m = max(w)
        w = (m+2, m+1) + w + (m+3, m+3)
        assert defect(w) == r
        repair(w)
        if r == 4:
            v = w + (m+4,)
            assert defect(v) == 3
            for p in (11,13,17):
                v = attach(v, prime_word(p))
            assert len(v) == 43 and gcd(*cut(v, 1)) == 1 and count(v, False)
            audit(v)
    assert totals["nonpositive stops"]
    for name, num in sorted(totals.items()):
        print(name, num)
