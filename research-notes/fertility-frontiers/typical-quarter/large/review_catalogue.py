"""Compare a second construction with the finite rebate catalogue in upper.py."""
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import comb

from upper import catalogue

if not __debug__:
    raise SystemExit("Enable assertions")


def multiply(a, b):
    return tuple(sum(a[j] * b[i-j] for j in range(i+1))
                 for i in range(min(len(a), len(b))))


@lru_cache(maxsize=4096)
def padding(n, j, width):
    # Coefficients of z^n follow from the binomial expansion.
    if j == 0:
        if n == 0:
            return (1,) + (0,) * (width-1)
        return tuple(comb(n+i-1, i) for i in range(width))
    return multiply(padding(n, j-1, width), (1, -1, 1) + (0,)*width)


def multisets(children, budget, first=0):
    # Children sorted by count. Reuse any index, never decrease it.
    yield ()
    for i in range(first, len(children)):
        child = children[i]
        if child[0] > budget:
            break
        for rest in multisets(children, budget // child[0], i):
            yield (child,) + rest


def inventory(limit, children, width):
    # Build the entire level from the previous threshold, with no prefix pruning.
    counts = Counter()
    next_children = []
    for parts in multisets(children, limit // 2):
        d = len(parts)
        product = (1,) + (0,)*(width-1)
        bins = balance = 0
        for _, g, b, series in parts:
            product = multiply(product, series)
            bins += g
            balance += b
        H, D = product[:2]
        # The first lift costs at least 3nH/4, the second costs at least as much.
        for n in range((4*limit)//(3*H)+1):
            slots = d + n//2
            if n == 1 or slots == 0:
                continue
            for j in range(slots//2+1):
                if D + H*(n-j) > limit:
                    continue
                p = multiply(product, padding(n, j, len(product)))
                m = bins + 4*(n-j)
                a = 1-j+balance
                tight = 2*j == slots
                for double in (False, True):
                    if double:
                        if tight or (n == 2 and d == 0):
                            continue
                        # z S(K S(P)), where K has coefficients 1,0,1,1,...
                        k = multiply(p[1:], (1, 0) + (1,)*len(p))
                        out = tuple(accumulate(k[1:]))
                        index = min(64, max(10, (m+28)//4))
                        charge = m*(m+4)*H
                    else:
                        out = tuple(accumulate(p[1:]))
                        index = min(64, (m+12)//2)
                        charge = 8*m*H
                    h = out[0]
                    if h > limit:
                        continue
                    cap = min(int(not (tight or double)), a)
                    counts[index, h, cap, charge, a] += 1
                    next_children.append((h, index, cap, out))
    return counts, sorted(next_children)


def check():
    # An edge doubles the count and loses at most two coefficients.
    highest_power = 9
    width = 2 + 2*highest_power
    children = []
    for exponent in range(1, highest_power+1):
        bound = 2**exponent
        counts, children = inventory(bound, children, width)
        actual = Counter(dict(catalogue(bound)))
        assert counts == actual
        print("cutoff", bound, "codes", len(children), "distinct charges and data", len(counts))


if __name__ == "__main__":
    check()
