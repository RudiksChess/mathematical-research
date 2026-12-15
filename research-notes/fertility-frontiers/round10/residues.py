"""Direct word checks of residues.md and a constructive lower census.

The census allows one nontrivial child, tight factors and both single
and double final maxima. Its counts are lower bounds only.
"""
import sys
from fractions import Fraction
from itertools import accumulate
from math import comb, gcd, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round8"))
from checks import count, words


def weak(w, hare, j):
    if j == 0:
        return count(w, hare)
    return sum(count(w[:i], hare)*weak(w[i:], hare, j-1) for i in range(len(w)+1))


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def direct():
    records = {}
    checked = mixed = even = 0
    for n in range(2, 9):
        for w in words(n):
            b = count(w, True)
            if b < 2 or n > 2*b or not count(w, False):
                continue
            d = weak(w, True, 1)
            if gcd(b, d) != 1:
                continue
            e = weak(w, True, 2)
            num = 2*b*e-d*(d+b)
            assert gcd(num, b) == 1 and num % b == -d*d % b
            assert d <= b*(2*n+1) and e <= d*(2*n+1)
            records.setdefault((b, d % b), (d, e, num))
            checked += 1
            mixed += b != count(w, False)
            even += b % 2 == 0
            # Tight singleton or equal pair joined on the left, then fresh lift.
            s = 2 + n % 2
            m = max(w)+1
            v = (m,)*(s-1)+w+(m+1, m+2)
            a = d+s*b
            assert count(v, True) == a
            assert 2*b*weak(v, True, 1) == a*a+3*a*b+num
            assert count(v, False) == weak(w, False, 1)+s*count(w, False)
            assert count(v[:-1], False) == count(w, False)
        count.cache_clear()
    print("words through length 8", checked, "mixed", mixed, "even", even)
    print("unit records", len(records))
    # Exact marker arithmetic for one large prime and two rough cofactors
    # per retained fraction. The numerical bounds here replace the sieve.
    y = max(b for b, _ in records)
    retained = {}
    for (b, u), (d, e, num) in records.items():
        retained.setdefault(Fraction(num, b), (b, d, e, num))
    P = 2**127-1  # Mersenne prime
    seen = {}
    for b, d, e, num in retained.values():
        v = (d*pow(P, -1, b)) % b
        found = 0
        while found < 2:
            v += b
            if v <= y or not prime(v) or num % v == 0:
                continue
            found += 1
            s, rem = divmod(P*v-d, b)
            assert rem == 0 and s >= 2
            da = P*v+e+s*d+b*comb(s+1, 2)
            assert gcd(da, P*v) == 1
            f = Fraction(num, b*v)
            assert f.denominator == b*v
            assert 2*max(abs(num), b*v)**2 < P
            key = da*pow(v, -1, P) % P
            assert (2*key*b*v-num) % P == 0
            assert key not in seen
            seen[key] = (b, v, num)
    print("retained fractions", len(retained), "unique marker residues", len(seen))


def power(s, n):
    return [1]+[comb(s+j-1, j) if s else 0 for j in range(1, n)]


def lift(g, doubled):
    # z S_1(g) + [doubled] u z^2 g
    h = list(accumulate(g[1:]))
    if doubled:
        for i, correction in enumerate(accumulate(accumulate(g[:-2])), 1):
            h[i] += correction
    return h


def padded(g, s, n):
    if not s:
        return g[:n]
    z = power(s, n)
    return [sum(g[i-j]*z[j] for j in range(i+1)) for i in range(n)]


def census(limit):
    all_units = [set() for _ in range(limit+1)]
    available = [set() for _ in range(limit+1)]

    def visit(g, doubled):
        b, d = g[:2]
        if gcd(b, d) == 1:
            all_units[b].add(d % b)
            if not doubled:
                available[b].add(d % b)
        for s in range((limit-d)//b+1):
            a = d+s*b
            # Any further lift costs a factor >= 2. Keep H,D plus
            # one extra term per further affordable lift.
            n = 2+(limit//a).bit_length()
            assert len(g) >= n
            f = padded(g, s, n)
            for mode in ([False] if s == 0 else [True] if s == 1 else [False, True]):
                visit(lift(f, mode), mode)

    for k in range(2, limit+1):
        f = power(k, 2+(limit//k).bit_length())
        visit(lift(f, False), False)
        if k >= 3:
            visit(lift(f, True), True)
    print("cutoff records W prime_records W_pr prime_max")
    for y in (32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384):
        if y > limit:
            break
        ns = range(2, y+1)
        ps = [p for p in ns if prime(p)]
        print(y, sum(len(all_units[b]) for b in ns),
              f"{sum(len(all_units[b])/b for b in ns):.5f}",
              sum(len(available[p]) for p in ps),
              f"{sum(len(available[p])/p for p in ps):.5f}",
              max(len(available[p]) for p in ps))


if __name__ == "__main__":
    direct()
    census(16384)
