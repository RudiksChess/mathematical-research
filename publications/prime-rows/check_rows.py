"""Compute the two lines of the H=17 table and test Lemma 6 on small words.

Use direct forward histograms. No inverse-count recurrence or precomputed
answers are used to generate the hare and tortoise counts.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       "research-notes/fertility-frontiers/round3"))
from check_thirteen import arrangements, norm, profiles, run


def prime(p):
    return p >= 2 and all(p % j for j in range(2, int(p ** .5) + 1))


def main():
    if not __debug__:
        sys.exit("Run with assertions enabled")
    h, t = Counter({(): 1}), Counter({(): 1})
    middle, roots = {}, {}
    words = []
    pref_checks = red_checks = inputs = 0

    @lru_cache(None)
    def binary(w):
        return sum(h[norm(w[:i])] * h[norm(w[i:])]
                   for i in range(len(w) + 1))

    for n in range(1, 9):
        for profile in profiles(n):
            for x in arrangements(list(profile)):
                h[run(x, False)] += 1
                t[run(x, True)] += 1
                inputs += 1
                if n <= 7:
                    words.append(x)

    for w, value in t.items():
        if value > 1 and h[w] and binary(w) == 17:
            middle.setdefault(value, w)
        if h[w] == 17 and value > 1 and set(Counter(w).values()) == {2}:
            roots.setdefault(value, w)

    for w in words:
        n = len(w)
        # A counterexample to prefix exclusion may stop inside Q.
        for i in range(n-1):
            for j in range(i+1, n):
                f, q = w[i:j], w[j:]
                if h[norm(f)] != 1 or not prime(h[norm(q)]) or h[norm(w[i:])]:
                    continue
                if i:
                    if w[i-1] > w[i]:
                        for k in range(j+1, n+1):
                            assert t[norm(w[:k])] == 0, (w,i,j,k)
                            pref_checks += 1
                elif t[w] > 1:
                    # Stronger finite test: a contiguous U inside Q suffices.
                    assert any(h[u] and binary(u) == h[norm(q)] and t[u] == t[w]
                               for a in range(len(q)) for b in range(a+1,len(q)+1)
                               for u in (norm(q[a:b]),)), (w,j)
                    red_checks += 1

    hp, tp = Counter(), Counter()
    for x in arrangements([2]*5):
        hp[run(x,False)] += 1
        tp[run(x,True)] += 1
    assert sum(hp.values()) == sum(tp.values()) == 113400
    for w, value in tp.items():
        if value > 1 and hp[w] == 17:
            roots.setdefault(value, w)
    print("Forward inputs through length eight", inputs)
    print("Double-occurrence inputs of length ten", sum(hp.values()))
    print("Prefix and reduction tests through length seven", pref_checks, red_checks)
    for label, cases in (("Middle", middle), ("Root", roots)):
        print(label, sorted(cases))
        for v, word in sorted(cases.items()):
            print(v, "".join(map(str,word)))
    assert set(middle) == {2,4,6,8} and set(roots) == {2,4,9}
    for text, expected in (("1214332455",2),("2113243455",9)):
        w = tuple(map(int,text))
        assert (hp[w],tp[w]) == (17,expected)


if __name__ == "__main__":
    main()
