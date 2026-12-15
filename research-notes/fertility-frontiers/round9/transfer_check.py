"""Direct minimum-cut and transfer checks. Requires round8/checks.py."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'round8'))
from checks import balance, count, lifts, spare, words


@lru_cache(None)
def leading(w):
    """Minimize the number of nonempty tortoise-positive factors by DP.
    Return order and total weight at this order. The empty suffix has 0 factors.
    """
    if not w:
        return -1, 1
    best, weight = len(w), 0
    for i in range(1, len(w)+1):
        t = count(w[:i], False)
        if t:
            order, ways = leading(w[i:])
            if order+1 < best:
                best, weight = order+1, 0
            if order+1 == best:
                weight += t*ways
    assert weight > 0
    return best, weight


def top(w):
    intervals = list(spare(w))
    return [(i, j) for i, j in intervals
            if not any(x <= i and j <= y and (i, j) != (x, y)
                       for x, y in intervals)]


def audit(w, totals):
    assert count(w, True) and count(w, False)
    inside = list(lifts(w))
    assert len(inside) == balance(w)
    result = []
    for i, j in top(w):
        totals['top spares'] += 1
        v = w[i:j]
        if count(v, False):
            continue
        e, _ = leading(v)
        local = sum(i <= x and y <= j for x, y in inside)
        assert e > 0 and local >= balance(v)+e, (w, v, local)
        totals['zero T'] += 1
        totals['strict'] += int(local > balance(v)+e)
        result.append((i, j, balance(v), e, local))
    return result


def attach(a, y):
    """Identify only the terminal maxima of A and Yv, then append a fresh top."""
    assert a[-1] == max(a) and a.count(a[-1]) == 1
    assert count(a, True) > 0 and not count(a, False)
    assert y and count(y, True) and count(y, False)
    shift = min(a)-1-max(y)
    y = tuple(x+shift for x in y)
    v = a[-1]
    result = a+y+(v, v+1)
    assert max(Counter(result).values()) <= 2
    e, q = leading(a)
    assert e >= 1 and leading(result) == (e-1, q*count(y, False))
    assert count(result, True) == count(a, True)*count(y+(v,), True)
    return result


def exhaustive():
    options = [w for n in range(1, 5) for w in words(n)
               if count(w, True) and count(w, False)]
    print('length words both_positive top_spares zero_T strict recovery_checks')
    all_totals = Counter()
    recovered = Counter()
    for n in range(1, 9):
        totals = Counter()
        for w in words(n):
            totals['words'] += 1
            if not count(w, True):
                continue
            if count(w, False):
                totals['positive'] += 1
                audit(w, totals)
            elif w.count(w[-1]) == 1:
                for y in options:
                    recovered_word = attach(w, y)
                    if count(recovered_word, False):
                        audit(recovered_word, recovered)
                        recovered['words'] += 1
                    totals['recoveries'] += 1
        print(n, *(totals[k] for k in ('words', 'positive', 'top spares',
                                       'zero T', 'strict', 'recoveries')))
        all_totals.update(totals)
        leading.cache_clear()
        count.cache_clear()
    print('total', dict(all_totals))
    print('positive recovered words', dict(recovered))

    return options


def examples(options):
    # The first word has a zero-tortoise-count spare of negative balance.
    # Replacing its initial singleton by a rising triple changes that balance.
    totals = Counter()
    examples = [(5, 4, 3, 6, 6, 2, 1, 7, 7, 8),
                (5, 6, 7, 4, 3, 8, 8, 2, 1, 9, 9, 10)]
    print('example data: H T (start,end,balance,order,contained lifts)')
    for a in examples:
        for y in options:
            audit(attach(a, y), totals)
        w = attach(a, (1,))
        records = audit(w, Counter())
        assert records and records[0][:2] == (0, len(a))
        print(w, count(w, True), count(w, False), records)

    # A chain of d full ternary joins, then a single fresh maximum.
    checks = 0
    for d in range(2, 7):
        y = (1,)
        for _ in range(d):
            m = max(y)+1
            y = y+(min(y)-1, min(y)-2, m, m)
        a = y+(max(y)+1,)
        assert leading(a)[0] == d-1
        for piece in options:
            w = a
            for _ in range(d-1):
                w = attach(w, piece)
                checks += 1
            assert count(w, False)
            assert audit(w, totals)[0][:2] == (0, len(a))
        leading.cache_clear()
        count.cache_clear()
    print('additional transfers', checks+len(examples)*len(options),
          'using', len(options), 'positive blocks, initial orders 1 to 5')
    print('additional interval checks', dict(totals))


if __name__ == '__main__':
    examples(exhaustive())
