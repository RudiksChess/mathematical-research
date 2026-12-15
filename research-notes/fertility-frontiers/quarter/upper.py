"""Exhaustive finite checks of the interval lemma and prime localization.

Run python3 -B upper.py | diff -u upper.txt -
The terminal maximum pair is forced by hare positivity. Generate all
permutations of the remaining multiset on the ordered alphabet 0,...,n-2.
Use the defining inverse root recurrence for counts, independently of the
tree rules used to locate lift intervals. All intervals are half open.
"""

from functools import cache
from math import factorial, isqrt


@cache
def count(word, hare):
    if not word:
        return 1
    maximum = word[-1]
    if max(word) > maximum:
        return 0
    return sum(
        count(word[:i], hare) * count(word[i:-1], hare)
        for i in range(len(word))
        if maximum not in (word[:i] if hare else word[i:-1])
    )


def balance(word):
    return sum((a < b) - (a > b) for a, b in zip(word, word[1:]))  # noqa: RUF007 - Python 3.9


def blocks(word, hare):
    """Take the longest positive prefix of each remaining suffix."""
    start = 0
    while start < len(word):
        end = next(j for j in range(len(word), start, -1) if count(word[start:j], hare))
        yield start, end
        start = end


def tortoise_lifts(word, start=0):
    if len(word) <= 1:
        return
    if word[-1] in word[:-1]:
        split = word.index(word[-1]) + 1
        yield from tortoise_lifts(word[:split], start)
        yield from tortoise_lifts(word[split:-1], start + split)
    elif count(word[:-1], False):
        yield start, start + len(word)
        yield from tortoise_lifts(word[:-1], start)
    else:
        children = list(blocks(word[:-1], False))
        assert len(children) == 2, word
        for a, b in children:
            yield from tortoise_lifts(word[a:b], start + a)


def hare_spares(word, start=0):
    if min(word) == max(word):
        return
    first = word.index(word[-1])
    slots = len(word) - first + 1
    children = list(blocks(word[:first], True))
    assert 1 <= len(children) <= slots, word
    if len(children) < slots:
        yield start, start + len(word)
    for a, b in children:
        yield from hare_spares(word[a:b], start + a)


def permutations(remaining, length):
    if length == 0:
        yield ()
        return
    for letter, available in enumerate(remaining):
        if available:
            remaining[letter] -= 1
            for suffix in permutations(remaining, length - 1):
                yield (letter,) + suffix
            remaining[letter] += 1


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def check(n):
    candidates = positive = intervals = primes = full = 0
    for prefix in permutations([2] * (n - 1), 2 * n - 2):
        word = prefix + (n - 1,) * 2
        candidates += 1
        p = count(word, True)
        if not p or not count(word, False):
            continue
        positive += 1
        lifts = list(tortoise_lifts(word))
        spares = list(hare_spares(word))
        assert len(lifts) == balance(word), (word, lifts)
        for a, b in spares:
            intervals += 1
            inside = sum(a <= c and d <= b for c, d in lifts)
            assert inside >= balance(word[a:b]) - 1, (word, a, b, lifts)
        if is_prime(p):
            primes += 1
            targets = [(a, b) for a, b in spares if count(word[a:b], True) == p]
            assert len(targets) == 1, (word, p, targets)
            a, b = targets[0]
            if (a, b) != (0, len(word)):
                full += 1
                assert balance(word) <= balance(word[a:b]) - 1, word
            assert all(a <= c and d <= b for c, d in lifts), (word, a, b, lifts)
    assert candidates == factorial(2 * n - 2) // 2 ** (n - 1)
    count.cache_clear()
    return candidates, positive, intervals, primes, full


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the finite checks are active.")
    print(
        "labels candidates jointly_positive spare_intervals prime_positive prime_full_root"
    )
    rows = []
    for n in range(2, 7):
        rows.append(check(n))
        print(n, *rows[-1])
    print("total", *(sum(column) for column in zip(*rows)))
