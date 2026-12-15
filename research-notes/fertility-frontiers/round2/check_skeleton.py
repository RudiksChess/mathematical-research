"""Encode and decode the two marked trees from the moment comparison."""
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from crosscheck import apply


def tree(p, labels, first):
    if not p:
        return None
    k = max(range(len(p)), key=lambda i: (labels[p[i]], -i if first else i))
    return p[k], tree(p[:k], labels, first), tree(p[k+1:], labels, first)


def ties(t, labels):
    if not t:
        return set()
    x, l, r = t
    result = ties(l, labels) | ties(r, labels)
    for child in (l,r):
        if child and labels[child[0]] == labels[x]:
            result.update((x, child[0]))
    return result


def encode(t, marked):
    if not t:
        return ()
    x, l, r = t
    a, b = encode(l, marked), encode(r, marked)
    if x not in marked and not (a and b):
        return a or b
    return ((x in marked, bool(a), bool(b)),) + a + b


def order(code):
    # List inorder indices of the marked vertices in postorder.
    ranks, flags = iter(range(len(code))), iter(code)
    def read():
        m, l, r = next(flags)
        left = read() if l else ()
        curr = (next(ranks),) if m else ()
        right = read() if r else ()
        return left + right + curr
    result = read() if code else ()
    assert not list(flags)
    return result


def decode(src, source, dest):
    idx, code = source
    slots, other = dest
    ino = dict(zip(order(code), (src[i] for i in idx)))
    fixed = dict(zip(slots, (ino[j] for j in order(other))))
    keep = iter(x for i, x in enumerate(src) if i not in idx)
    return tuple(fixed[i] if i in fixed else next(keep) for i in range(len(src)))


def check(profile):
    labels = tuple(i for i, c in enumerate(profile) for _ in range(c))
    base = tuple(range(len(labels)))
    total = 0
    for p in permutations(base):
        marks = set()
        for i, x in enumerate(p):
            for y in p[i+1:]:
                if labels[y] > labels[x]:
                    break
                if labels[y] == labels[x]:
                    marks.update((x,y))
        def describe(out, t):
            code = encode(t, marks)
            assert len(code) <= max(0,2*len(marks)-1)
            return tuple(i for i,x in enumerate(out) if x in marks), code
        z = apply(p, base, True)
        orig = describe(z, tree(p, base, True))
        for first in (True,False):
            t = tree(p, labels, first)
            assert marks == ties(t, labels)
            v = apply(p, labels, first)
            alt = describe(v, t)
            assert decode(z, orig, alt) == v and decode(v, alt, orig) == z
            total += 1
    print(profile, total)


if __name__ == '__main__':
    for prof in ((),(1,)*5,(5,),(2,1,3),(3,2,1,1),(2,2,2,2),(1,2,3,2)):
        check(prof)
