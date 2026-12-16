"""Test repeated branching from the word semantics and truncated weak cuts."""
from pathlib import Path
from math import comb, gcd
from itertools import accumulate
import sys

if not __debug__:
    raise SystemExit("Keep assertions on")
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "round8"))
from checks import count, spare
from tree import weak


def join(a, b):
    return tuple(i+max(b) for i in a) + b + (max(a)+max(b)+1,)


def pad(a, s):
    assert s == 0 or s >= 2
    if s%2:
        a, s = join(a, (1, 1)), s-3
    for _ in range(s//2):
        a = join(a, (1,))
    return a


def times(x, y):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(min(len(x),len(y)))]


def exponents(s, size):
    return [comb(s+i-1,i) if s else int(i==0) for i in range(size)]


def lift(x, s):
    return list(accumulate(times(x, exponents(s,len(x)))[1:]))


def variance(x):
    h,d,e=x[:3]
    return 2*h*e-d*(d+h)


def tree(w):
    intervals = [(i,j) for i,j in spare(w) if count(w[i:j],True)>1024]
    def visit(a,b):
        inner=[(i,j) for i,j in intervals if a<=i and j<=b and (i,j)!=(a,b)]
        kids=[(i,j) for i,j in inner if not any(c<=i and j<=d and (c,d)!=(i,j) for c,d in inner)]
        ch=[visit(i,j) for i,j in kids]
        if not ch:
            return 1,0
        return sum(n for n,_ in ch),max(d for _,d in ch)+int(len(ch)>1)
    return visit(0,len(w))


def square(x,s):
    h,d,e=x[:3]
    t=2*d+s*h
    y=lift(times(x,x),s)
    assert y[0]==h*t and 2*y[1]==t*t+3*h*t+2*variance(x)
    assert y[1]%h==d*d%h
    if h%2 and t%2 and gcd(h,d)==1:
        assert (gcd(t,variance(x))==1)==(gcd(y[0],y[1])==1)
    return y


def check_words():
    n=0
    for i in range(2,22):
        x=lift(exponents(i,8),0)
        for s in range(2,18):
            z=lift(x,s)
            if z[0]%2 and gcd(*z[:2])==1:
                for k in range(3,20,2):
                    square(z,k)
                    n+=1
    print("odd unit square tests",n)
    assert n>300


def run(depth):
    w=(2,3,4,5,1,6,7,8,9)
    x=[weak(w,i) for i in range(depth+3)]
    print("depth leaves shift bits(H) bit_ratio direct_word_length")
    for r in range(depth+1):
        h,d=x[:2]
        assert h%2 and gcd(h,d)==1 and variance(x)>0
        if r<=3:
            assert tree(w)==(2**r,r)
            assert count(w,False)>0 and x[:3]==[weak(w,i) for i in range(3)]
            assert max(w.count(j) for j in set(w))<=2
            assert len([1 for i,j in spare(w) if count(w[i:j],True)>1024])==2**(r+1)-1
        print(r,2**r,s if r else 0,h.bit_length(),f"{h.bit_length()/2**r:.5f}",len(w) if r<=3 else "-")
        if r==depth:
            break
        s=3
        N=variance(x)
        while gcd(2*d+s*h,N)!=1:
            s+=2
        x=square(x,s)
        if r<3:
            w=pad(join(w,w),s)
            w=w+(max(w)+1,)


if __name__=="__main__":
    check_words()
    run(13)
