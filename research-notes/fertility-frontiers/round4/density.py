"""Finite checks of the two-parameter construction in density.md."""
from progression import tight, count, binary, Counter


def wrapped(seed, size):
    w = seed
    while len(w) < size:
        w = (max(w),) + w + (max(w)+1,)
    assert len(w) == size
    return w


def check(d, s):
    q = wrapped((1,2,3), d)
    p = wrapped((3,3,2,1,2,4,5), s)
    assert (count(q,True),binary(q,True),count(q,False),binary(q,False)) == (5,5*d-1,2*d-1,(d+1)**2-2)
    q = tuple(x + max(p)-1 for x in q)
    p = p[:-1] + q[-1:]
    v = q + p + (max(q)+1,)
    n = (d+1)**2-2 + (2*d-1)*s
    assert 4*n-1 == (2*d-1)*(2*d+5+4*s)
    assert (count(v,True),binary(v,True),count(v,False)) == (10,10*(d+s)+3,n)
    c, rem = divmod(n-10*(d+s)-3,10)
    assert rem == 0
    if 2 <= c <= 100:
        low = tight([1]*(c%2) + list(range(1, c-c%2)))
        u = tuple(x+max(low) for x in v) + low + (max(v)+max(low)+1,)
        missing = sorted(x for x,r in Counter(u).items() if r==1)
        z = tight(([0,0] if len(missing)%2 == 0 else [])+missing)
        m = max(u)+1
        w = (m,) + u + (m,) + z + (m+1,m+1)
        assert set(Counter(w).values()) == {2}
        assert count(w,True) == count(w,False) == n
    count.cache_clear()
    print(d, s, n, c, 'full' if 2 <= c <= 100 else 'core')


if __name__ == '__main__':
    for d in range(7,38,10):
        for s in range(7,38,10):
            check(d,s)
