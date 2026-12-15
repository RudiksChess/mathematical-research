"""Exhaustive checks of five.md, using independent direct stack simulation.

Enumerate all normalized inputs with letter multiplicities at most two,
including words with singletons. Each map preserves alphabet and multiplicities.
Omitted output targets have H = 0 and cannot violate the proposition.
The full (2,2,2,2,2) test also runs separately. Python 3.9+, stdlib only.
"""
from collections import Counter
import sys


def outputs(w, pop_equal):
    result, stack = [], []
    for x in w:
        while stack and (stack[-1] < x or pop_equal and stack[-1] == x):
            result.append(stack.pop())
        stack.append(x)
    return tuple(result + stack[::-1])


def inputs(counts, w=()):
    if not any(counts):
        yield w
    for i, freq in enumerate(counts):
        if freq:
            counts[i] -= 1
            yield from inputs(counts, w + (i,))
            counts[i] += 1


def patterns(n):
    if n == 0:
        yield ()
    for first in (1, 2):
        if first <= n:
            for rest in patterns(n-first):
                yield (first,) + rest


def trial(rows):
    total, small, count = 0, Counter(), 0
    for pattern in rows:
        h, t = Counter(), Counter()
        for w in inputs(list(pattern)):
            h[outputs(w, False)] += 1
            t[outputs(w, True)] += 1
            total += 1
        for w, hw in h.items():
            if len(w) > 1 and w[-2] == w[-1] and hw == 5:
                count += 1
                small[t[w]] += 1
                if t[w] > 2:
                    raise RuntimeError((w, hw, t[w]))
    return total, count, dict(sorted(small.items()))


if __name__ == "__main__":
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print("family | #inputs | #doubled_max_H5 | T histogram")
    for n in range(1, bound+1):
        print(n, *trial(patterns(n)), sep=" | ", flush=True)
    print("5 doubles", *trial([(2,)*5]), sep=" | ")
    for code, expected in (("221133", 1), ("4234211355", 2), ("4412321355", 0)):
        w = tuple(map(int, code))
        val = tuple(sum(outputs(y, eq) == w for y in inputs([0]+[2]*max(w))) for eq in [False,True])
        if val != (5, expected):
            raise RuntimeError((code, val))
        print(code, val)
