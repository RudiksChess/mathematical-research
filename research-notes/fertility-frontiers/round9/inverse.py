"""Finite checks of the tree estimates and residue extraction in inverse.md."""
import sys
from collections import Counter
from math import factorial, gcd, isqrt, prod
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'round8'))
from checks import balance, blocks, count, lifts, words
from tree import weak


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q)+1))


def truncation(w, cut, depth=0, start=0):
    """Return unpaid unit length, frontier, and all real charges in this tree."""
    h = count(w, True)
    if h == 1:
        return len(w), [], []
    a = w.count(w[-1])
    children = list(blocks(w[:-a], True))
    spare = len(children) <= a
    here = depth, start, start+len(w)
    if spare and len(w) <= cut:
        return 0, [here], []
    length, frontier, charges = 0, [], []
    for i, j in children:
        size, leaves, branch = truncation(w[i:j], cut, depth+int(spare), start+i)
        length += size
        frontier.extend(leaves)
        charges.extend(branch)
    if spare:
        charges.append((*here, length))
        length = 0
    return length, frontier, charges


def check(w, cut, totals):
    h = count(w, True)
    d = weak(w, 1)
    intervals = list(lifts(w))
    virtual, frontier, charges = truncation(w, cut)
    P = prod(count(w[l:r], True) for _, l, r in frontier)
    assert h >= P and virtual*h <= 2*(d-h)
    for depth, _, _, length in charges:
        for i in range(1, min(depth+1, 3)+1):
            assert P*length**(i+1) <= 2**(i+1)*factorial(i+1)*(d-h)
            totals[f'level {i} charge checks'] += 1
    m = [0]*4
    residues = {}
    for depth, l, r in frontier:
        if depth:
            m[min(depth, 3)] += 1
            continue
        v = w[l:r]
        inside = sum(l <= i and j <= r for i, j in intervals)
        if inside >= balance(v):
            continue
        m[0] += 1
        q = count(v, True)
        y = v[:-1]
        assert l > 0 and w[l-1] == v[-1] and v.count(v[-1]) == 1
        assert count(y, True) and count(y, False) and weak(y, 1) == q
        assert len(y) < 2*q and weak(v, 1) == q+weak(y, 2)
        if gcd(h, d) == 1 and prime(q):
            assert q not in residues
            residues[q] = weak(v, 1)
    for i in range(1, 5):
        large = [(l, r) for depth, l, r, _ in charges if depth+1 == i and i < 4]
        outside = sum(y-x > cut and not any(l <= x and y <= r for l, r in large)
                      for x, y in intervals)
        assert outside <= 2*len(charges)+sum(m[:i])
        totals['cumulative lift checks'] += 1
    if residues:
        A = prod(residues)
        C, remainder = divmod(h, A)
        assert remainder == 0 and gcd(A, C) == 1
        assert (d-C*sum(A//q*b for q, b in residues.items())) % A == 0
        totals['nonempty residue checks'] += 1
    return h, d, residues


def example(q):
    a = (1, 2)
    extra = (q+1)//2-3
    while extra:
        n = 3 if extra % 2 else 2
        v = max(a)+1
        a = (v,)*(n-1)+a+(v+1,)
        extra -= n
    v = max(a)+1
    return (v,)+a+(v, v+1)


def test():
    totals = Counter()
    for n in range(1, 9):
        for w in words(n):
            if count(w, True) and count(w, False):
                totals['normalized positive words'] += 1
                for cut in range(n+1):
                    check(w, cut, totals)
        count.cache_clear()
        weak.cache_clear()
    for name, total in sorted(totals.items()):
        print(name, total)
    w = ()
    labels = (5, 11, 13, 17)
    for q in labels:
        a = example(q)
        if not w:
            w = a
        else:
            w = tuple(x+max(w) for x in a)+w
            w += (max(w)+1,)
    assert count(w, False)
    h, d, residues = check(w, len(w), totals)
    assert h == prod(labels) and set(residues) == set(labels)
    print('four-factor example', len(w), 'letters, H', h, 'D', d, 'offsets', residues)


if __name__ == '__main__':
    test()
