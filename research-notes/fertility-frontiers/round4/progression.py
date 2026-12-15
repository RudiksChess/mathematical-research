"""Construct double-occurrence witnesses for (283+130*j, 283+130*j).
Python >= 3.9. Run without arguments for the full regression checks.
"""
from collections import Counter
from functools import cache


def tight(letters):
    """Increasing list, allowing an initial equal pair when length is even."""
    if len(letters) <= 2:
        return tuple(letters)
    return (letters[-2],) + tight(letters[:-2]) + (letters[-1],)


def build(j, compressed=False):
    assert j >= 0
    p = (3, 3, 2, 1, 2, 4, 5)
    for _ in range(5 + 5*j):
        p = (max(p),) + p + (max(p)+1,)
    a = max(p)
    if compressed:
        q = (a+1, a, 1, 4, a, a+1, a+2)
    else:
        q = tuple(x+a-1 for x in (4,3,1,2,3,4,5))
    p = p[:-1] + q[-1:]
    v = q + p + (max(q)+1,)
    k = 3+3*j
    low = tight([1]*(k % 2 == 0) + list(range(1, k+1-(k % 2 == 0))))
    u = tuple(x+max(low) for x in v) + low + (max(v)+max(low)+1,)
    missing = sorted(x for x, count in Counter(u).items() if count == 1)
    if len(missing) % 2 == 0:
        missing = [0, 0] + missing
    c = tight(missing)
    m = max(u)+1
    word = (m,) + u + (m,) + c + (m+1, m+1)
    return p, q, v, low, u, c, word


def splits(w, hare):
    if w[-1] != max(w):
        return
    for i in range(len(w)):
        left, right = w[:i], w[i:-1]
        if w[-1] not in (left if hare else right):
            yield left, right


@cache
def count(w, hare):
    if not w:
        return 1
    return sum(count(a,hare)*count(b,hare) for a,b in splits(w,hare))


def binary(w, hare):
    return sum(count(w[:i],hare)*count(w[i:],hare) for i in range(len(w)+1))


def inverse(w, hare):
    if not w:
        yield ()
        return
    for a,b in splits(w,hare):
        if count(a,hare) * count(b,hare):
            for left in inverse(a,hare):
                for right in inverse(b,hare):
                    yield left + w[-1:] + right


def forward(w, hare):
    stack, out = [], []
    for x in w:
        while stack and (stack[-1] < x or (not hare and stack[-1] == x)):
            out.append(stack.pop())
        stack.append(x)
    return tuple(out + stack[::-1])


def check(j, compressed):
    p, q, v, low, u, c, w = build(j, compressed)
    s, n = 17+10*j, 283+130*j
    assert len(p) == s
    assert (count(p,True),binary(p,True),count(p[:-1],False),binary(p[:-1],False)) == (2,2*s+1,1,s)
    assert (count(q,True),binary(q,True),count(q,False),binary(q,False)) == (5,34,13,62)
    assert (count(v,True),binary(v,True),count(v,False)) == (10,10*(s+7)+3,n)
    for z in (low,c):
        for hare in (False,True):
            assert (count(z,hare),binary(z,hare)) == (1,len(z)+1)
    assert (count(u,True),binary(u,True),count(u,False)) == (10,n,n)
    assert set(Counter(w).values()) == {2}
    assert len(w) == 42 + 16*j - 4*compressed
    for hare in (False,True):
        assert count(w,hare) == n
        if j <= 1:
            inputs = list(inverse(w,hare))
            assert len(inputs) == len(set(inputs)) == n
            assert all(forward(x,hare) == w for x in inputs)
    count.cache_clear()
    print(j, n, len(w), 'compressed' if compressed else 'ordinary')
    if not j:
        print(*w)


if __name__ == '__main__':
    for j in range(7):
        for compressed in (False,True):
            check(j,compressed)
