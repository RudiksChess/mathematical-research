"""Verify one prime with 31 surviving large vertices from actual words."""
from pathlib import Path
from math import gcd, isqrt
from functools import lru_cache
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"audit"))
from balanced import join, pad, count, weak, spare, tree

if not __debug__:
    raise SystemExit("Run with assertions enabled")

p = 3072007631241316025530673009513287852846433415390250593009025545561907
certificate = {
    p: [2, 3, 97, 108289, 665591, 626489, 372079163, 3238821306913897056143252859290011233623],
    372079163: [2, 7, 13, 2044391],
    3238821306913897056143252859290011233623: [2, 49589905179423767, 32656054646559137147533],
    49589905179423767: [2, 1621, 9349, 1636119827],
    1636119827: [2, 11, 2833, 26251],
    32656054646559137147533: [2, 3, 907112629071087142987],
    907112629071087142987: [2, 3, 23, 43, 419, 2828198828929],
    2828198828929: [2, 3, 11, 31, 257, 2711],
}

@lru_cache(None)
def certify(n):
    if n < 10**7:
        assert n >= 2 and all(n % i for i in range(2, isqrt(n)+1))
        return
    f = certificate[n]
    m = n-1
    for q in f:
        assert 1 < q < n and m%q == 0
        certify(q)
        while m%q == 0:
            m //= q
    assert m == 1
    for a in range(2,1000):
        if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q in f):
            print("order",n-1,"base",a)
            return
    raise AssertionError(n)

def finish(w,s):
    v = pad(w,s)
    return v+(max(v)+1,)

def inspect(w):
    intervals = list(spare(w))
    assert (0,len(w)) in intervals
    def visit(a,b):
        h = count(w[a:b],True)
        inside = [(i,j) for i,j in intervals if a<=i and j<=b and (i,j)!=(a,b)]
        kids = [visit(i,j) for i,j in inside if not any(
            c<=i and j<=d and (c,d)!=(i,j) for c,d in inside)]
        large = [(t,c,n) for t,c,n in kids if c>1024]
        if large:
            assert len(large)==2 and large[0][0]!=large[1][0]
            assert gcd(large[0][1],large[1][1])==1
        return tuple(sorted(t for t,c,n in kids)),h,int(h>1024)+sum(n for t,c,n in kids)
    return visit(0,len(w))

certify(p)
a,b = (2,3,4,5,1,6,7,8,9),(2,3,1,4,5,6,7,7,8)
for s,t in [(4,2),(3,3),(3,2)]:
    w = join(a,b)
    a,b = finish(w,s),finish(join(w,(1,2)),t)
y = pad(join(a,b),90)
v = y+(max(y)+1,)
assert max(map(v.count,set(v)))==2
h,d,e = (weak(y,j) for j in range(3))
assert d==count(v,True)==p and count(y,False)>0 and e%p
assert weak(v,1)==d+e
assert h**1000>p**969 and h**100<p**97
assert inspect(v)[1:]==(p,31) and tree(v)==(16,4)
print("p",p)
print("prefix length",len(y),"prefix count",h)
print("T(prefix)",count(y,False))
print("offset",e%p)
print("large vertices 31, leaves 16, branching depth 4")
