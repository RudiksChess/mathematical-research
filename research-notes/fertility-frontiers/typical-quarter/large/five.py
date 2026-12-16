"""Check the five-pool CRT moments. Run with python3 -B large/five.py."""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product
from math import comb, gcd, prod, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round8"))
from tree import weak
from checks import count
from arithmetic import prime

PRIMES = (103, 107, 109, 113, 127, 131, 137, 139, 149, 151)
X = 171*prod(PRIMES[1::2])
assert all(map(prime, PRIMES))
assert prod(PRIMES[::2])**5 > (2*X)**4
assert prod(PRIMES[1::2])*PRIMES[-2] <= X


invariants = {}


def sieve(limit):
    alive = bytearray([1])*(limit+1)
    for d in range(2, isqrt(limit)+1):
        if alive[d]:
            alive[d*d::d] = bytes((limit-d*d)//d+1)
    return [d for d in range(2, limit+1) if alive[d]]


def certified_prime(n, divisors):
    if n % 2 == 0 or pow(2, n-1, n) != 1:
        return False
    m = n-1
    factors = []
    for p in divisors:
        if p*p > m:
            break
        if m % p == 0:
            factors.append(p)
            while m % p == 0:
                m //= p
    if m > 1:
        factors.append(m)
    # The order of a passing base is n-1, hence phi(n) >= n-1.
    for a in range(2, 1000):
        if pow(a, n-1, n) != 1:
            return False
        if all(pow(a, (n-1)//p, n) != 1 for p in factors):
            return True
    raise ValueError("unresolved primality at " + str(n))


def lifts(p):
    """Read off D after a tight shift of 12 or 123 and a fresh maximum."""
    seen = set()
    for w in ((1, 2), (1, 2, 3)):
        assert count(w, False)
        h, d, e, g = (weak(w, j) for j in range(4))
        s, r = divmod(p-d, h)
        if r or s < 2:
            continue
        f = p + e + s*d + comb(s+1, 2)*h
        if f % p and f % p not in seen:
            seen.add(f % p)
            E = f + g + s*e + comb(s+1, 2)*d + comb(s+2, 3)*h
            invariants[p, f] = 2*p*E-f*(f+p)
            yield p, f
    assert seen


def planted(k):
    """Synthetic residues producing one forced simultaneous hit at distance k."""
    x = X + 1
    while gcd(x, prod(PRIMES)) != 1:
        x += 1
    base = PRIMES[::2]
    other = PRIMES[1::2][:k]+base[k:]
    pools = []
    for i in range(5):
        labels = {(row[i], x*pow(prod(row)//row[i], -1, row[i]) % row[i])
                  for row in (base, other)}
        pools.append(sorted(labels))
    return pools, x


def audit(pools, k=0, planted_hit=None):
    labels = []
    hits = defaultdict(list)
    offsets = set()
    prime_hits = 0
    if not k:
        divisors = sieve(isqrt(2*X))
    for row in product(*pools):
        factors = tuple(h for h, d in row)
        b = prod(factors)
        D = sum(d*(b//h) for h, d in row)
        assert gcd(b, D) == 1 and X >= D+b
        if not k:
            N = sum((b//h)**2*invariants[h, d] for h, d in row)
        for n in range(X+1+(D-X-1) % b, 2*X+1, b):
            assert (n-D)//b >= 2 and b**5 > n**4
            hits[n].append(factors)
            if not k and certified_prime(n, divisors):
                prime_hits += 1
                if N % n:
                    offsets.add((n, N*pow(2*b, -1, n) % n))
        labels.append((b, D, factors))

    def distance(u, v):
        return sum(a != b for a, b in zip(u, v))

    def tally(rows):
        return Counter(distance(u, v) for u in rows for v in rows)

    observed = Counter()
    for rows in hits.values():
        observed.update(tally(rows))
    if k:
        assert tally(hits[planted_hit])[k] >= 2

    direct = Counter()
    periods = [Fr(0) for _ in range(6)]
    for (b, D, u), (c, F, v) in product(labels, repeat=2):
        r = distance(u, v)
        g = gcd(b, c)
        step = b*c//g
        assert (step <= X) == (r <= 1)
        periods[r] += Fr(X, b*c)
        if (D-F) % g:
            continue
        if r == 0:
            assert D == F
        t = D+b*((F-D)//g * pow(b//g, -1, c//g) % (c//g))
        direct[r] += (2*X-t)//step-(X-t)//step
    assert all(observed[r] == direct[r] for r in range(6)), (observed, direct)
    M = sum(Fr(1, b) for b, _, _ in labels)
    assert sum(periods) == X*M*M
    R = sum(direct[2+r]-periods[2+r] for r in range(4))
    variance = (X-len(hits))*M*M + sum((len(rows)-M)**2 for rows in hits.values())
    assert variance == (R + direct[0]+direct[1]-periods[0]-periods[1]
                        + 2*M*(X*M-direct[0]))
    tag = f"synthetic k={k}" if k else "word labels"
    print(tag, "pool sizes", list(map(len, pools)), "products", len(labels))
    if not k:
        print("  certified prime hits", prime_hits, "distinct nonzero prime offsets", len(offsets))
    print("  ordered common hits by distance", [direct[r] for r in range(6)])
    print("  centered sum for distances 2 through 5", R)


if __name__ == "__main__":
    print("X", X)
    audit([[label for p in PRIMES[i:i+2] for label in lifts(p)]
           for i in range(0, 10, 2)])
    for k in range(1, 6):
        pools, n = planted(k)
        audit(pools, k, n)
