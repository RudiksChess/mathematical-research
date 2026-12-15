"""Test both numbered assertions in the crossing lemma of prime-rows."""
from collections import Counter
from functools import lru_cache
from check import words, normalize, forward, omega


def audit():
    h, t = Counter({(): 1}), Counter({(): 1})

    @lru_cache(None)
    def counts(w):
        r = normalize(w)
        return h[r], t[r]

    @lru_cache(None)
    def middle(q, p, target):
        for i in range(len(q)):
            for j in range(i + 1, len(q) + 1):
                u = q[i:j]
                a, b = counts(u)
                if a and b == target and sum(counts(u[:s])[0]*counts(u[s:])[0]
                                             for s in range(len(u)+1)) == p:
                    return True
        return False

    print("length\twords\tFQ\tPFR\tT_above_one")
    for n in range(1, 9):
        targets = [w for w in words(n) if max(Counter(w).values()) <= 2]
        h.update(forward(w, True) for w in targets)
        t.update(forward(w, False) for w in targets)
        pairs = prefixes = reduced = 0
        for w in targets:
            for j in range(1, n):
                q = w[j:]
                p = counts(q)[0]
                if p < 2 or omega(p) != 1:
                    continue
                for i in range(j):
                    if i and w[i-1] <= w[i]:
                        continue
                    if counts(w[i:j])[0] != 1 or counts(w[i:])[0]:
                        continue
                    if i:
                        for end in range(j+1, n+1):
                            prefixes += 1
                            assert not counts(w[:end])[1], (w, i, j, end)
                    else:
                        pairs += 1
                        if t[w] > 1:
                            reduced += 1
                            assert middle(q, p, t[w]), (w, j)
        print(n, len(targets), pairs, prefixes, reduced, sep="\t")
        counts.cache_clear()


if __name__ == '__main__':
    audit()
