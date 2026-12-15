"""Joint fertility counts by exact multiset enumeration. Python 3.9+."""
from collections import Counter
from math import factorial
from pathlib import Path
import csv


def words(q, k):
    """Every word with k copies of each of 1,...,q, in lexicographic order."""
    remaining = [k] * q
    def extend(prefix):
        if len(prefix) == q * k:
            yield prefix
        for i, left in enumerate(remaining):
            if left:
                remaining[i] -= 1
                yield from extend(prefix + str(i+1))
                remaining[i] += 1
    if not (1 <= q <= 9 and k >= 1):
        raise ValueError("Use 1 to 9 distinct single-digit letters and k >= 1")
    return extend("")


def sort(word, tortoise):
    stack, result = [], []
    for letter in word:
        while stack and (stack[-1] < letter or (tortoise and stack[-1] == letter)):
            result.append(stack.pop())
        stack.append(letter)
    return ''.join(result + stack[::-1])


def enumerate_pairs(q, k):
    size = factorial(q*k) // factorial(k)**q
    h, t = (Counter(sort(w, mode) for w in words(q, k)) for mode in (False, True))
    assert sum(h.values()) == sum(t.values()) == size
    counts, example = Counter(), {}
    for w in words(q, k):
        pair = h[w], t[w]
        counts[pair] += 1
        example.setdefault(pair, w)
    assert sum(counts.values()) == size
    for i in (0, 1):
        assert sum(p[i]*n for p,n in counts.items()) == size
    return [(k,q,a,b,counts[a,b],example[a,b]) for a,b in sorted(counts)]


if __name__ == '__main__':
    assert [sort(w, True) for w in words(2,2)] == ['1122','1122','1212','1122','1212','2112']
    assert all(sort(w, False) == '1122' for w in words(2,2))
    with Path(__file__).with_name('joint.csv').open('w',newline='') as out:
        table = csv.writer(out,lineterminator='\n')
        table.writerow(['k','alphabet_size','hare','tortoise','target_count','first_target'])
        for k,q in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3)]:
            rows = enumerate_pairs(q,k)
            table.writerows(rows)
            print(k, q, sum(row[-2] for row in rows), len(rows), [r[2:4] for r in rows if r[2]==r[3]>0][:6])
