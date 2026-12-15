"""Exact common support and moment comparisons. Run python3 -B checks.py.
All inputs through length seven independently verified by direct simulation.
Output recursion and forest-cost estimates through length ten. Profiles
are listed in descending label order. Constant profiles with no unequal
adjacent pair are omitted above length seven.
"""
import itertools, collections
from functools import lru_cache

@lru_cache(None)
def outputs(p):
    if not p:
        return {(): 1}
    if p[0] == 0:
        return outputs(p[1:])
    n = len(p)
    tail = (n,) * p[0]
    results = collections.Counter()
    for l in itertools.product(*(range(x + 1) for x in p[1:])):
        r = tuple((x - y for (x, y) in zip(p[1:], l)))
        for (a, x) in outputs(l).items():
            for (b, y) in outputs(r).items():
                results[a + b + tail] += x * y
    return dict(results)

def compositions(n):
    if not n:
        yield ()
    for i in range(1, n + 1):
        for z in compositions(n - i):
            yield ((i,) + z)

def words(p):
    if not any(p):
        yield ()
    for (i, x) in enumerate(p):
        if x:
            for w in words(p[:i] + (x - 1,) + p[i + 1:]):
                yield ((len(p) - i,) + w)

def run(w, hare):
    stack = []
    out = []
    for x in w:
        while stack and (stack[-1] < x or (stack[-1] == x and (not hare))):
            out.append(stack.pop())
        stack.append(x)
    return tuple(out + stack[::-1])

def forward(p):
    c = collections.Counter()
    for w in words(p):
        h = run(w, True)
        if h == run(w, False):
            c[h] += 1
    return c

@lru_cache(50000)
def cost(w):
    if not w:
        return 0
    m = max(w)
    d = 0
    start = 0
    for (i, x) in enumerate(w):
        if x == m:
            if i == 0 or w[i - 1] != m:
                d += 1 + max(0, cost(w[start:i]) - 2)
            start = i + 1
    return d + cost(w[start:])

def stats(v):
    return (len(v), sum(v), sum((x * x for x in v)), sum((x ** 3 for x in v)), sum((x ** 4 for x in v)))

def verify(n):
    table = {}
    comparisons = 0
    equal = [0] * 5
    checked = 0
    for p in compositions(n):
        if min(p) == max(p) and n > 7:
            continue
        out = outputs(p)
        if n <= 7:
            assert out == forward(p)
            for w in words(p):
                assert (w in out) == (cost(w) == 1)
        else:
            assert all((cost(w) == 1 for w in out))
        table[p] = stats(out.values())
        checked += len(out)
    for (p, v) in table.items():
        for (i, (a, b)) in enumerate(zip(p, p[1:])):
            if a >= b:
                continue
            q = p[:i] + (b, a) + p[i + 2:]
            u = table[q]
            comparisons += 1
            for (j, (x, y)) in enumerate(zip(v, u)):
                assert x >= y, (p, q, j, x, y)
                equal[j] += int(x == y)
    print(n, len(table), checked, comparisons, *equal, sep='\t', flush=True)
    outputs.cache_clear()
    cost.cache_clear()
if __name__ == '__main__':
    print('length', 'profiles', 'support_words', 'comparisons', 'ties_q0', 'ties_q1', 'ties_q2', 'ties_q3', 'ties_q4', sep='\t')
    for n in range(1, 11):
        verify(n)
