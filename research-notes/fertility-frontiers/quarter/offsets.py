"""Checks for offsets.md. Python 3.9+, standard library only."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, gcd, prod

if not __debug__:
    raise RuntimeError("Run without -O")


def stack(w, tortoise):
    out, buf = [], []
    for a in w:
        while buf and (buf[-1] < a or (tortoise and buf[-1] == a)):
            out.append(buf.pop())
        buf.append(a)
    return tuple(out + buf[::-1])


def words(counts, w=()):
    if not any(counts):
        yield w
    for j, c in enumerate(counts, 1):
        if c:
            counts[j - 1] -= 1
            yield from words(counts, w + (j,))
            counts[j - 1] += 1


@lru_cache(maxsize=50000)
def count(w, tortoise):
    if not w:
        return 1
    m = max(w)
    if w[-1] != m:
        return 0
    return sum(
        count(w[:i], tortoise) * count(w[i:-1], tortoise)
        for i in range(len(w))
        if m not in (w[i:-1] if tortoise else w[:i])
    )


@lru_cache(maxsize=10000)
def cuts(w, t, j):
    if j == 0:
        return count(w, t)
    return sum(count(w[:i], t) * cuts(w[i:], t, j - 1) for i in range(len(w) + 1))


def tight(singles, base=None):
    if base is None:
        assert len(singles) % 2
        w, singles = singles[:1], singles[1:]
    else:
        assert len(singles) % 2 == 0
        w = (base, base)
    for i in range(0, len(singles), 2):
        w = (singles[i],) + w + (singles[i + 1],)
    return w


def pad(c):
    assert c >= 2
    if c % 2:
        return tight(tuple(range(2, c - 1)), 1)
    return tight(tuple(range(1, c)))


def join(a, b):
    left = tuple(i + max(b) for i in a)
    return left + b + (max(left) + 1,)


def seed(a, k):
    s = (a + 1) // 2 - 3
    y = join(pad(s), (1, 2)) if s else (1, 2)
    w = y + (max(y) + 1,)
    for _ in range(k):
        w = (w[-1],) + w + (w[-1] + 1,)
    return w


def complete(w):
    singles = tuple(sorted(j for j, c in Counter(w).items() if c == 1))
    c = tight(singles, None if len(singles) % 2 else min(w) - 1)
    x = max(w) + 1
    target = (x,) + w + (x,) + c + (x + 1, x + 1)
    assert set(Counter(target).values()) == {2}
    assert count(target, False) == cuts(w, False, 1)
    assert count(target, True) == count(w, True)


def small():
    seen = done = 0
    for k in range(1, 8):
        for pattern in product((1, 2), repeat=k):
            if sum(pattern) > 7:
                continue
            ws = list(words(list(pattern)))
            for t in (False, True):
                actual = Counter(stack(v, t) for v in ws)
                for w in ws:
                    assert count(w, t) == actual[w]
            seen += len(ws)
            if sum(pattern) <= 5:
                for w in ws:
                    complete(w)
                    done += 1
    print("stack and root, both maps", seen)
    print("completion of arbitrary nonempty targets", done)


def wraps():
    cases = 0
    for k in range(1, 5):
        for pattern in product((1, 2), repeat=k):
            if sum(pattern) > 4:
                continue
            for y in words(list(pattern)):
                v = k + 1
                w = y + (v,)
                w1 = (v,) + w + (v + 1,)
                for t, before, after in [(False, w, w1), (True, y, w1[:-1])]:
                    for j in range(4):
                        assert cuts(after, t, j) == sum(
                            (i + 1) * cuts(before, t, j - i) for i in range(j + 1)
                        )
                cases += 1
    print("wraps on all prefixes through length four", cases)


def construction():
    for c in range(2, 21):
        for t in (False, True):
            for j in range(4):
                assert cuts(pad(c), t, j) == comb(c + j - 1, j)
    tests = 0
    for aa in [(5,), (9,), (11,), (13,), (15,), (5, 5), (5, 9), (11, 13), (5, 9, 11)]:
        a = prod(aa)
        d = sum(a // b * ((b * b + 6 * b + 1) // 4) for b in aa)
        if all(gcd(b, a // b) == 1 for b in aa):
            assert gcd(d, a) == 1
        for kk in product(range(3), repeat=len(aa)):
            blocks = [seed(b, j) for b, j in zip(aa, kk)]
            for c in range(2, 6):
                w = pad(c)
                for block in blocks:
                    w = join(block, w)
                assert count(w, False) == a
                assert cuts(w, False, 1) == d + a * (2 * sum(kk) + c)
                assert count(w, True) == prod(b + 4 * j for b, j in zip(aa, kk))
                complete(w)
                tests += 1
    print("seeds, joins and completion", tests)


if __name__ == "__main__":
    small()
    wraps()
    construction()
