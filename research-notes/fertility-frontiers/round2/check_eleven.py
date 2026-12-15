"""Check local lemmas by forward histograms and witnesses by inverse counts."""
from collections import Counter
from pathlib import Path
import sys
from check_seven import balance, normalize, profiles, run, words

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from moments import arrangements, inverse_count


def check(n, counts):
    seen = high = local = 0
    row = Counter()
    for p in profiles(n):
        h, t = Counter(), Counter()
        for x in words(list(p)):
            h[run(x, False)] += 1
            t[run(x, True)] += 1
            seen += 1
        for w, v in h.items():
            d = balance(w)
            if v <= 4:
                local += 1
                b = sum(counts[normalize(w[:i])]*counts[normalize(w[i:])]
                        for i in range(1,n))
                if v == 1 and d == 0 and b <= 2:
                    assert n == b+1
                if v == 2:
                    assert b >= 4 or (b == 1 and n == 2)
                if v == 3 and d == 1:
                    assert b == 3 or b >= 6
                if v == 4 and d >= 1:
                    assert b >= 4
            if v == 11 and d >= 2:
                high += 1
                assert d == 2 and max(balance(w[:i]) for i in range(n+1)) == 2
                if n == 6:
                    assert t[w] == 11 and all(balance(w[:i]) < 2 for i in range(n))
            if v == 11 and all(x == 2 for x in p):
                row[t[w]] += 1
                assert t[w] <= 2
        counts.update(h)
    print(n, seen, local, high, sorted(row.items()))


if __name__ == '__main__':
    counts = Counter()
    print('length inputs small-count-targets high-targets double-row-histogram')
    for n in range(1,9):
        check(n, counts)
    for i, code in enumerate(('121325544366','211325443566','523114532466')):
        w = tuple(map(int, code))
        pair = (inverse_count(w, True), inverse_count(w, False))
        assert set(Counter(w).values()) == {2} and pair == (11,i)
        print(code, pair)
    # On six doubled letters every positive hare target ends with 66.
    seen, row = 0, Counter()
    for prefix in arrangements((2,)*5):
        seen += 1
        w = prefix + (5,5)
        if inverse_count(w,True) == 11:
            row[inverse_count(w,False)] += 1
    assert seen == 113400 and set(row) == {0,1,2}
    print("six doubled letters", seen, sorted(row.items()))
