"""Finite adversarial audit using forward maps, independent of inverse recurrences.

Every input on a gapless ordered alphabet, with letter multiplicities 1 or 2,
is visited once. Subwords are compressed before looking up their counts.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod


def inputs(n):
    for pairs in range(n // 2 + 1):
        k = n - pairs
        for doubles in combinations(range(k), pairs):
            remaining = [1 + (x in doubles) for x in range(k)]

            def fill(w):
                if len(w) == n:
                    yield w
                    return
                for x in range(k):
                    if remaining[x]:
                        remaining[x] -= 1
                        yield from fill(w + (x,))
                        remaining[x] += 1

            yield from fill(())


def run(w, hare):
    if not w:
        return w
    m = max(w)
    i = w.index(m) if hare else len(w) - 1 - w[::-1].index(m)
    return run(w[:i], hare) + run(w[i + 1:], hare) + (m,)


counts = {True: Counter({(): 1}), False: Counter({(): 1})}


@lru_cache(maxsize=150000)
def get(w, hare):
    rank = {x: i for i, x in enumerate(sorted(set(w)))}
    return counts[hare][tuple(rank[x] for x in w)]


def pieces(w, hare):
    # Inspect every positive interval, then merge overlaps to get components.
    end = [0] * len(w)
    for i in range(len(w)):
        end[i] = max(j for j in range(i + 1, len(w) + 1) if get(w[i:j], hare))
    a = 0
    while a < len(w):
        b = end[a]
        for i in range(a + 1, b):
            assert end[i] <= b, ("positive union", w, hare, a, i, b, end[i])
        assert b == len(w) or w[b - 1] > w[b], ("descent", w, a, b)
        yield a, b
        a = b


def delta(w):
    return sum(int(x < y) - int(x > y) for x, y in zip(w, w[1:]))


def lifts(w, offset=0):
    if len(w) < 2:
        return
    i = w.index(w[-1])
    if i < len(w) - 1:
        blocks = [(0, i + 1), (i + 1, len(w) - 1)]
    else:
        blocks = list(pieces(w[:-1], False))
        if len(blocks) == 1:
            yield offset, offset + len(w)
    for a, b in blocks:
        assert get(w[a:b], False)
        yield from lifts(w[a:b], offset + a)


def spares(w, offset=0):
    i = w.index(w[-1])
    if not i:
        return
    assert all(x == w[-1] for x in w[i:])
    blocks = list(pieces(w[:i], True))
    slots = len(w) - i + 1
    assert 1 <= len(blocks) <= slots
    if len(blocks) < slots:
        yield offset, offset + len(w)
    else:
        assert prod(get(w[a:b], True) for a, b in blocks) == get(w, True)
    for a, b in blocks:
        yield from spares(w[a:b], offset + a)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def audit(n, examples):
    size = 0
    for w in inputs(n):
        size += 1
        for hare in counts:
            counts[hare][run(w, hare)] += 1
    joint = intervals = localized = 0
    for w in sorted(counts[True].keys() & counts[False].keys()):
        if len(w) != n:
            continue
        joint += 1
        h, t = get(w, True), get(w, False)
        ll = list(lifts(w))
        assert len(ll) == delta(w) and 2**len(ll) <= h, (w, h, t, ll)
        assert t <= prod(b - a for a, b in ll), ("gain", w, h, t, ll)
        found = False
        for a, b in spares(w):
            intervals += 1
            e = w[a:b]
            inside = sum(a <= x and y <= b for x, y in ll)
            assert inside >= delta(e) - 1, ("interval", w, a, b, ll)
            if inside < delta(e):
                examples.setdefault("loss of one", (w, (a, b), delta(e), ll))
                if prime(h) and all(m == 2 for m in Counter(w).values()):
                    examples.setdefault("loss on double prime target", (w, (a, b), h, t, ll))
            if prime(h) and get(e, True) == h:
                assert not found
                found = True
                if all(m == 2 for m in Counter(w).values()):
                    assert inside == len(ll), ("localization", w, a, b, ll)
                    localized += 1
                elif inside != len(ll):
                    examples.setdefault("nonuniform localization fails", (w, (a, b), h, ll))
        assert found == prime(h)
    return size, joint, intervals, localized


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    examples = {}
    print("length inputs positive_both spare_intervals double_prime_positive")
    for n in range(1, 9):
        print(n, *audit(n, examples), flush=True)
    assert "loss on double prime target" in examples
    assert "nonuniform localization fails" in examples
    for label, witness in examples.items():
        print(label, witness)
