"""Finite checks for density-one.md. Python 3.9+, next to progression.py."""
from progression import count, binary, tight, Counter


def wrap(w, shared):
    a = max(w) + (not shared)
    return (a,) + w + (a+1,)


def check(h, ell):
    d0, d = (h+1)//2, (ell+1)//2
    q = (1,2)
    for _ in range((h-5)//4):
        q = wrap(q,False)
    q += (max(q)+1,)
    assert len(q) == d0
    for hare in (False,True):
        assert count(q,hare)==h and binary(q,hare)==(h*h+6*h+1)//4
    for _ in range((d-d0)//2):
        q = wrap(q,True)
    g = (h*h+6*h+1)//4 + h*(d-d0)
    assert (count(q,True),binary(q,True),count(q,False),binary(q,False)) == (h,g,ell,(d+1)**2-2)
    for s in range(7,1000,2):
        n = (d+1)**2-2 + ell*s
        diff = n - 2*g - h*(2*s+1)
        if diff >= 4*h and (2*n-1)%h == 0:
            break
    else:
        raise AssertionError((h,ell))
    assert not (4*n-1)%ell and not diff%(2*h)
    c = diff//(2*h)
    p = (3,3,2,1,2,4,5)
    for _ in range((s-7)//2):
        p = wrap(p,True)
    q = tuple(x+max(p)-1 for x in q)
    p = p[:-1]+q[-1:]
    v = q+p+(max(q)+1,)
    assert count(v,True)==2*h and binary(v,True)==n-diff and count(v,False)==n
    low = tight([1]*(c%2) + list(range(1,c-c%2)))
    u = tuple(x+max(low) for x in v)+low+(max(v)+max(low)+1,)
    assert binary(u,True)==count(u,False)==n
    missing = sorted(x for x,r in Counter(u).items() if r==1)
    z = tight(([0,0] if len(missing)%2 == 0 else [])+missing)
    m = max(u)+1
    w = (m,) + u + (m,) + z + (m+1,m+1)
    assert set(Counter(w).values()) == {2}
    assert count(w,True) == count(w,False) == n
    print(h,ell,s,c,n,len(w))
    count.cache_clear()


if __name__=='__main__':
    for h,ell in [(5,13),(5,17),(13,29),(13,37),(17,37),(17,41),(29,61)]:
        check(h,ell)
