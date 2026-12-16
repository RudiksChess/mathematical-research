"""Direct checks of forced-fork examples and markers separated by arity."""
from pathlib import Path
from math import gcd
from fractions import Fraction as Q
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"audit"))
from distinct import direct, extend
from balanced import join, pad, times, variance, spare, count, weak, tree
from checks import words

if not __debug__:
    raise SystemExit("Enable assertions")

def shape(w):
    nodes = list(spare(w))
    def at(a,b):
        inside = [(i,j) for i,j in nodes if a<=i and j<=b and (a,b)!=(i,j)]
        return tuple(sorted(at(i,j) for i,j in inside if not any(
            c<=i and j<=d and (c,d)!=(i,j) for c,d in inside)))
    assert (0,len(w)) in nodes
    return at(0,len(w))

def retained(w):
    def visit(x):
        sub = [(i,j) for i,j in spare(x) if (i,j)!=(0,len(x))
               and count(x[i:j],True)>1024]
        kids = [x[i:j] for i,j in sub if not any(
            c<=i and j<=d and (c,d)!=(i,j) for c,d in sub)]
        shapes = [shape(y) for y in kids]
        return 1+sum(visit(y) for y,t in zip(kids,shapes) if shapes.count(t)==1)
    return visit(w)

for a,b,p,r,threshold in [
    ((1,2),(1,2,3,3),101,42,(3,5)),
    ((2,3,1,4,5,6,6),(2,2,3,3,1,4,5,5),65203,34416,(4,5))]:
    y = join(a,b)
    h,d,e = [weak(y,i) for i in range(3)]
    assert count(y,False)>0 and d==p and e%p==r
    assert h**threshold[1]>p**threshold[0] and h==count(a,True)*count(b,True)
    assert len(shape(y+(max(y)+1,)))==2
    print("prefix",y,"H,D,E,T",h,d,e,count(y,False),"offset",r)

targets = {2,5,11,13,19}
avoid = 1
for n in range(1,8):
    for w in words(n):
        h = count(w,True)
        if h in targets and count(w,False) and gcd(weak(w,1),h)==1 and (0,n) in spare(w):
            print("side unit",w,h,weak(w,1))
            targets.remove(h)
            avoid *= h
    if not targets:
        break
assert not targets

depth = 12
seeds = [(2,3,4,5,1,6,7,8,9),(2,3,1,4,5,6,7,7,8)]
pair = [[weak(w,i) for i in range(depth+3)] for w in seeds]
two = [weak((1,2),i) for i in range(depth+3)]
print("seed shapes",*(shape(w) for w in seeds))
for level in range(1,depth+1):
    p = times(*pair)
    a,s = extend(p,avoid)
    b,t = extend(times(p,two),avoid*a[0])
    pair = [a,b]
    assert gcd(a[0],b[0])==gcd(a[0]*b[0],avoid)==1
    assert all(variance(x)>0 for x in pair)
    sizes = '-'
    if level<=3:
        p = join(*seeds)
        seeds = [pad(p,s),pad(join(p,(1,2)),t)]
        seeds = [w+(max(w)+1,) for w in seeds]
        assert [len(shape(w)) for w in seeds]==[2,3]
        for w,x in zip(seeds,pair):
            direct(w,x,level)
            assert retained(w)>=2**level-1
        sizes = tuple(map(retained,seeds))
    print(level, "shifts",s,t,"bits",a[0].bit_length(),b[0].bit_length(),"retained",sizes)

A,S,Y = Q("2.72182"),Q(".29818"),Q("5.742")
assert 2*A+S<Y and Q(".05192")*Y<S
v,alpha = Q(".161"),Q(".05192")
assert 5*v>Q(4,5) and 6*v<1<7*v
assert 6*v*(1+alpha)<1+5*v*alpha
assert 5*v+Q(13,150)*Q(9,4)==1
print("five-pool mass exponent",5*v*alpha)
