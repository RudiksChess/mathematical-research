"""Construct k-uniform targets with prescribed hare and tortoise counts.

Example: python3 witness.py 2 2 2 --t 80
The number of factors specifies k. No external packages required.
"""
from collections import Counter
from itertools import count
from math import prod


def normalize(w):
    ranks = {x: i for i, x in enumerate(sorted(set(w)), start=1)}
    return tuple(ranks[x] for x in w)


def join(left, right, top):
    assert left and right and max(right) < left[-1] < top
    return left + right + [top]


def tight(length, fresh):
    assert length > 0
    w = [next(fresh)] * (2 - length % 2)
    while len(w) < length:
        w = join([next(fresh)], w, next(fresh))
    return w


def double(a, b, t):
    fresh = count()
    x, block = tight(a - 1, fresh), tight(b - 1, fresh)
    r = tight(t - a - 3, fresh)
    z, u, v, top = (next(fresh) for _ in range(4))
    first = [z] + r + [u] + x + [u]
    singles = sorted(x for x, c in Counter(first + block).items() if c == 1)
    c = [-1, -1] if len(singles) % 2 == 0 else [singles.pop(0)]
    for i in range(0, len(singles), 2):
        c = join([singles[i]], c, singles[i + 1])
    return first + [v] + block + [v] + c + [top] * 2


def setup(factors):
    k = len(factors)
    assert k >= 3 and min(factors) >= 2
    fresh = count()
    # Reserve infinity-like labels for the prefix and the outer maxima.
    w, z, q, u, v, top = range(-6, 0)
    a = sorted(factors, key=lambda x: x != 3)
    x = tight(a[0] - 1, fresh)
    blocks = [tight(b - 1, fresh) for b in a[1:]]
    if k % 2 == 0 and all(b == 3 for b in a):
        for i in range(k - 2):
            blocks[i] = [u if i < (k - 2) // 2 else q] * 2
        p = [z] * (k - 1) + [w] * k + [q]
        high = [q, z]
    else:
        need = k - 3
        for block in blocks:
            weight = block.count(block[-1])
            if weight <= need:
                block[-weight:] = [u] * weight
                need -= weight
        assert need == 0
        p = [z] * (k - 1)
        high = [u, z]
    fixed = Counter(x + sum(blocks, []))
    missing = [[i] * (k - c) for i, c in sorted(fixed.items()) if i >= 0]
    offset = len(p) + 2 + a[0]
    return fresh, p, x, blocks, high, missing, offset


def threshold(factors):
    if len(factors) == 2:
        return factors[0] + 4
    *_, missing, offset = setup(factors)
    k = len(factors)
    return offset + sum(map(len, missing)) + len(missing) + 2*k + k*(2*k + 1)


def witness(factors, t):
    k = len(factors)
    if k < 2 or min(factors) < 2 or t < threshold(factors):
        raise ValueError("Need at least two factors >=2 and t >= threshold(factors)")
    if k == 2:
        word = double(*factors, t)
    else:
        fresh, p, x, blocks, high, missing, offset = setup(factors)
        d, total = len(missing), sum(map(len, missing))
        length = t - offset
        m = d + 2*k
        base = m + total + k*(m + 1 - d)
        # Pick the first m with the required residue and enough length.
        m += (length - base + k) // (k + 1)
        m += (length - total - m) % k
        excess = m + total + k*(m + 1 - d) - length
        assert 0 <= excess <= k*k and excess % k == 0
        leaves = missing[:]
        for _ in range(excess // k):
            label = next(fresh)
            leaves.extend([[label], [label] * (k - 1)])
        while len(leaves) < m + 1:
            leaves.append([next(fresh)] * k)
        c1, c2, c3 = ([next(fresh)] * k for _ in range(3))
        levels = list(reversed([next(fresh) for _ in range(m)]))
        # Assign all six reserved names above the ordinary labels.
        names = {name: next(fresh) for name in range(-6, 0)}
        lift = lambda seq: [names.get(i, i) for i in seq]
        u, v, top = lift([-3, -2, -1])
        r = leaves.pop()
        for root in reversed(levels):
            r = join(r, leaves.pop(), root)
        assert len(r) == length
        roots = lift(high) + levels
        c = join(c3, c2, levels[-1])
        c = join(c, c1, levels[-2])
        for i in reversed(range(m)):
            c = join(c, [levels[i]] * (k - 2), roots[i])
        word = lift(p) + r + [u] + x + [u, v]
        for b in blocks:
            word.extend(lift(b) + [v])
        word.extend(c + [top] * k)
    assert set(Counter(word).values()) == {k}
    return normalize(word)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("factors", nargs="+", type=int)
    parser.add_argument("--t", type=int)
    args = parser.parse_args()
    lower = threshold(args.factors)
    t = lower if args.t is None else args.t
    output = witness(args.factors, t)
    print("k", len(args.factors), "H", prod(args.factors), "T", t,
          "threshold", lower, "length", len(output))
    print(*output)
