"""Independent inverse counts, forward stack histograms and finite tests."""
from collections import Counter
from functools import lru_cache
from math import prod, comb, log2
from witness import witness, threshold, normalize


def inverse(w, hare):
    # Split the input at the first/last maximum. Work on half-open intervals.
    # Nearest earlier larger/equal letters restrict possible interval starts.
    stack, last, floor, equal = [], {}, [], []
    for i, x in enumerate(w):
        while stack and w[stack[-1]] <= x:
            stack.pop()
        floor.append(stack[-1] + 1 if stack else 0)
        equal.append(last.get(x, -1))
        last[x] = i
        stack.append(i)

    @lru_cache(None)
    def f(i, j):
        if j - i < 2:
            return 1
        if i < floor[j-1]:
            return 0
        # The right child, when nonempty, must itself end in its maximum.
        lo, hi = max(i, floor[j-2]), j - 1
        if hare:
            while equal[hi] >= i:
                if equal[hi] != hi - 1:
                    return 0
                hi -= 1
        else:
            lo = max(lo, equal[j-1] + 1)
        return sum(left * f(s, j - 1) for s in range(lo, hi + 1)
                   if (left := f(i, s)))
    result = f(0, len(w))
    f.cache_clear()
    return result


def forward(w, hare):
    stack, result = [], []
    for c in w:
        while stack and (stack[-1] < c or (not hare and stack[-1] == c)):
            result.append(stack.pop())
        stack.append(c)
    return tuple(result + stack[::-1])


def omega(n):
    total, p = 0, 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            total += 1
        p += 1
    return total + (n > 1)


def words(n):
    if n == 0:
        yield ()
        return
    for w in words(n - 1):
        d = max(w, default=0)
        for a in range(1, d + 1):
            yield w + (a,)
        for a in range(1, d + 2):
            yield tuple(i + (i >= a) for i in w) + (a,)


def exhaustive(limit):
    print("length\twords\tequality\tpositive_pairs\tmin_slack")
    h, t = {}, {}

    @lru_cache(None)
    def cuts(w, hare):
        # Enumerate weighted decompositions into nonempty positive factors.
        if not w:
            return (1,)
        values = h if hare else t
        res = [0] * (len(w) + 1)
        for i in range(1, len(w) + 1):
            weight = values.get(normalize(w[:i]), 0)
            if weight:
                for j, c in enumerate(cuts(normalize(w[i:]), hare)):
                    res[j + 1] += weight * c
        return tuple(res)

    def leading(w, hare):
        return next((i - 1, v) for i, v in enumerate(cuts(w, hare)) if v)

    for n in range(1, limit + 1):
        for hist, hare in [(h, True), (t, False)]:
            hist.update(Counter(forward(w, hare) for w in words(n)))
        count, eq, positives, least = 0, 0, 0, n
        for w in words(n):
            count += 1
            a, b = h.get(w, 0), t.get(w, 0)
            assert (a, b) == (inverse(w, True), inverse(w, False)), w
            i, p = leading(w, True)
            j, q = leading(w, False)
            slack = omega(p) + j - i
            assert slack >= 0, w
            least = min(least, slack)
            if slack == 0:
                eq += 1
                # Check by searching for the actual contiguous prime pieces.
                @lru_cache(None)
                def pieces(start, hp, tp):
                    if hp == 1:
                        return tp == 1
                    for l in range(start, n):
                        for r in range(l + 1, n + 1):
                            u = normalize(w[l:r])
                            y = t.get(u, 0)
                            if not y or tp % y:
                                continue
                            for k in range(leading(u, True)[0] + 1, n - r + 1):
                                if any(x != w[r] for x in w[r:r+k]) or w[r] <= max(u):
                                    break
                                x = sum(comb(k + 1, s) * v
                                        for s, v in enumerate(cuts(u, True)))
                                if hp % x == 0 and omega(x) == 1 and pieces(r+k, hp//x, tp//y):
                                    return True
                    return False
                assert pieces(0, p, q), (w, p, q)
                pieces.cache_clear()
            if a:
                d = sum((x < y) - (x > y) for x, y in zip(w, w[1:]))
                interior = cuts(w, True)[2] if n > 1 else 0
                assert a >= 2**d and interior >= 2**d * (n - 1 - d/2), w
            if a and b:
                positives += 1
                k = w.count(max(w))
                if k >= 2 and omega(a) < k:
                    assert log2(b) <= log2(2*a)**2/4 + 1e-10, w
        print(n, count, eq, positives, least, sep="\t")


def constructions():
    print("k\tH\tfirst_T\tlast_T\tchecked\tmax_length")
    cases = [(2, 2), (3, 5), (2, 2, 2), (3, 3, 3), (2, 4, 7), (3, 3, 3, 3),
             (3, 3, 3, 2), (5, 4, 7, 8), (3,)*5, (3,)*6, (3,)*5+(4,),
             (2,)*7, (3,)*8, (2, 3, 4, 5, 6, 7, 8, 9, 10)]
    for factors in cases:
        k, h = len(factors), prod(factors)
        start = threshold(factors)
        # A full length cycle plus a nonlocal point.
        seq = list(range(start, start + k*(k+1))) + [start + 211]
        longest = 0
        for t in seq:
            w = witness(factors, t)
            assert set(Counter(w).values()) == {k}
            assert inverse(w, True) == h, (factors, t, "H")
            assert inverse(w, False) == t, (factors, t, "T")
            longest = max(longest, len(w))
        print(k, h, start, seq[-1], len(seq), longest, sep="\t")


if __name__ == "__main__":
    exhaustive(7)
    constructions()
