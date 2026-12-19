"""Exact finite checks for where-to-go-next.md. Python 3, standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import comb, factorial, gcd, log, prod


def log_bounds(x, terms=100):
    """Rational enclosures via the odd-power expansion of 2 atanh."""
    assert x > 0
    z = (x - 1) / (x + 1)
    s = sum(2 * z**j / j for j in range(1, 2 * terms, 2))
    err = 2 * abs(z)**(2 * terms + 1) / ((2 * terms + 1) * (1 - z*z))
    return s - err, s + err


def budget(alpha, bilinear):
    r = 2 / (1 - alpha)
    b = (7 - r) / 4 if bilinear and alpha < F(1, 3) else F(1)
    lo, hi = log_bounds(4 / b)
    if b > 1:
        l, h = log_bounds((4 - 4/b) / 3)
        lo, hi = lo + (b - 1)*l, hi + (b - 1)*h
    l, h = log_bounds(F(3))
    lower, upper = r - 1 + lo/h, r - 1 + hi/l
    assert 0 < lo and int(lower) == int(upper) and upper - lower < F(1, 10**10)
    return int(upper) + 1, float(upper)


def check_budgets():
    for percent, old, simple, new in [
        (5, 4, 3, 2), (8, 4, 3, 2), (20, 5, 3, 3), (25, 5, 3, 3),
        (30, 5, 4, 3), (50, 8, 5, 5), (75, 16, 9, 9)]:
        alpha = F(percent, 100)
        k, value = budget(alpha, True)
        assert (int(4 / (1-alpha)), budget(alpha, False)[0], k) == (old, simple, new)
        print(f"alpha={percent/100:.2f}  B={old}/{simple}/{k}  threshold={value:.8f}")
    for d in (4, 5):
        h = (d - 1) / log(d)
        print(f"delta_{d} = {h*log(h)-h+1:.11f} (decimal approximation)")


def radical(n):
    r = 1
    for p in range(2, n+1):
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
    return r


def check_products():
    # Include non-coprime terms, non-squarefree strides and B=1.
    terms = [(10, 12), (4, 4), (3, 8), (5, 9)]
    table = {k: radical(k) for k in range(1, 100)}
    ratios = set()
    images = defaultdict(set)
    for factors in product(range(30, 53), repeat=3):
        for last in (13, 17, 19):
            ms = factors + (last,)
            n = prod(ms)
            if any(table[a] != a for a in ms):
                continue
            if any(gcd(ms[i], ms[j]) > 1 for i in range(4) for j in range(i)):
                continue
            W = 1
            for (t, b), m in zip(terms, ms):
                g = gcd(t, b)
                B = b // g
                u = m // gcd(m, table[B])
                assert gcd(u, B) == 1
                c = next(c for c in range(1, B+1) if (c*u-t//g) % B == 0)
                w = g*c*u
                assert w % b == t % b and t <= w <= t + 120*b
                W *= w
            ratios.add(F(W, n))
            images[W].add(n)
    assert images and max(map(len, images.values())) <= len(ratios)
    print("Progression check:", len(images), "products,", len(ratios), "multipliers")


def words(counts, prefix=""):
    if not sum(counts):
        yield prefix
        return
    for j, left in enumerate(counts):
        if left:
            counts[j] -= 1
            yield from words(counts, prefix + str(j+1))
            counts[j] += 1


def stack(w, cap):
    stack, output = [], []
    for x in w:
        while stack and (stack[-1] < x or
                         (len(stack) >= cap and stack[-cap:] == [x]*cap)):
            output.append(stack.pop())
        stack.append(x)
    return "".join(output + stack[::-1])


def pivot(w, first):
    if not w:
        return ""
    x = max(w)
    j = w.index(x) if first else w.rindex(x)
    return pivot(w[:j], first) + pivot(w[j+1:], first) + x


def check_capacities():
    for size in [2, 3, 4]:
        f = [Counter() for _ in range(3)]
        for w in words([3]*size):
            out = [stack(w, cap) for cap in (1, 2, 3)]
            assert out[0] == pivot(w, False) and out[2] == pivot(w, True)
            for counter, target in zip(f, out):
                counter[target] += 1
        expected = factorial(3*size)//6**size
        assert all(sum(counts.values()) == expected for counts in f)
        seen = defaultdict(dict)
        for w in sorted(f[0].keys() & f[1].keys() & f[2].keys()):
            a, b, c = [counts[w] for counts in f]
            seen[a,c].setdefault(b, w)
        pairs = [(key, d) for key, d in sorted(seen.items()) if len(d)>1]
        print("3-uniform alphabet",size,"inputs",expected,"positive ambiguous endpoint pairs",len(pairs))
        if pairs:
            (a,c), examples = pairs[0]
            for b, w in sorted(examples.items())[:2]:
                print(" ", w, (a,b,c))
            return
    raise AssertionError("No ambiguity in this range")



# Derive the seed tables entirely from the forward rule, including each
# nonempty substring. This does not use the inverse recursion in the note.

@lru_cache(None)
def histogram(counts, cap):
    return Counter(stack(w, cap) for w in words(list(counts)))


def nonempty_record(w, cap):
    def f(v):
        counts = tuple(v.count(x) for x in '123')
        return histogram(counts, cap)[v]

    ans = [0]*len(w)
    for mask in range(1 << (len(w)-1)):
        ends = [0] + [i for i in range(1,len(w)) if mask & (1 << (i-1))] + [len(w)]
        ans[len(ends)-2] += prod(f(w[i:j]) for i,j in zip(ends,ends[1:]))
    return tuple(ans)


def check_records():
    a, b = "221121333", "212211333"
    for cap in (1,2,3):
        x, y = (nonempty_record(w, cap) for w in (a, b))
        print("capacity", cap, x, y)
        assert x[-1] == y[-1] == 1
        if cap == 2:
            assert x[0] == 3 and y[0] == 7 and all(i <= j for i,j in zip(x,y))
        else:
            assert x == y


def joined_record(a, b, cap):
    w = Counter()
    for i, x in enumerate(a, 1):
        for j, y in enumerate(b, 1):
            w[i+j] += x*y
    result = Counter()
    for s in range(len(a)+len(b)+1):
        for i in range(1,4):
            slots = 1+min(i,cap)
            first = sum(comb(slots,l)*w[s+l] for l in range(slots+1))
            for t in range(4-i):
                c = int(i==3) if t==0 else comb(2-i,t-1)
                result[s+1+t] += c*first
    return tuple(result[j] for j in range(1, len(a)+len(b)+4))


def check_join():
    # Compare the join formula with direct forward evaluation on all
    # rearrangements of 222111333 and each of its substrings.
    for m in (1,2,3):
        assert joined_record((1,2,1),(1,2,1),m) == nonempty_record("222111333",m)
    leaf = {x: tuple(nonempty_record(w,m) for m in (1,2,3))
            for x,w in zip("AB",("221121333","212211333"))}
    for r in range(1,9):
        outputs = []
        for i in range(r+1):
            leaves = "B"*i+"A"*(r-i)
            v = leaf[leaves[0]]
            for x in leaves[1:]:
                v = tuple(joined_record(v[m-1],leaf[x][m-1],m) for m in (1,2,3))
            outputs.append(v)
        assert len({(a,c) for a,b,c in outputs}) == 1
        assert outputs[0][0][0] == 1 and outputs[0][2][0] >= 18**r
        middle = [b[0] for a,b,c in outputs]
        assert middle == sorted(set(middle))
        if r <= 3:
            print("leaves", r, "hare", outputs[0][2][0], "middle", middle)


if __name__ == "__main__":
    check_budgets()
    check_products()
    check_capacities()
    check_records()
    check_join()
