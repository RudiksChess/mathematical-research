"""Check spare-vertex compression against direct weak cuts. Python 3.9+."""
from math import prod, comb
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round8'))
from checks import balance, blocks, count, words
from tree import weak


def compress(w):
    """Return w exponent, j exponent and immediate retained child trees."""
    a=w.count(w[-1])
    if a==len(w):
        return a,0,()
    y=w[:-a]
    children=[compress(y[l:r]) for l,r in blocks(y,True)]
    r=len(children)
    b=sum(x[0] for x in children)
    j=sum(x[1] for x in children)
    sub=tuple(t for x in children for t in x[2])
    if r==a+1:
        return b+1,j+(a==2),sub
    assert (a,r) in [(1,1),(2,1),(2,2)]
    return 0,0,((a,r,b,j,sub),)


def mul(x,y):
    return [sum(x[i]*y[k-i] for i in range(k+1)) for k in range(len(x))]


def power(b,n):
    return [1]+[comb(b+i-1,i) for i in range(1,n+1)]


def evaluate(t,n):
    """Compute F through degree n, using only the coded tree."""
    a,r,w,j,children=t
    p=n+a+1-r
    x=power(w,p)
    for _ in range(j):
        x=mul(x,[1,0]+[1]*(p-1))
    for child in children:
        x=mul(x,evaluate(child,p))
    z=power(1,p)
    g=mul(x,z)
    if (a,r)==(1,1):
        return g[1:]
    if (a,r)==(2,2):
        y=mul(g,z)
        return [g[i+1]+(y[i-1] if i else 0) for i in range(n+1)]
    h=mul(g[1:],z)
    return [g[i+2]+(h[i-1] if i else 0) for i in range(n+1)]


def nodes(t):
    yield t
    for child in t[-1]:
        yield from nodes(child)


def main():
    records=set()
    seen=spare=admissible=0
    for n in range(1,9):
        for w in words(n):
            if not count(w,True):
                continue
            seen+=1
            b,j,forest=compress(w)
            if b or j or not forest:
                continue
            spare+=1
            t,=forest
            f=evaluate(t,3)
            expected=[weak(w,i) for i in range(4)]
            assert [sum(f[:i+1]) for i in range(4)]==expected
            all_nodes=list(nodes(t))
            assert prod(a[2]+1 for a in all_nodes)<=f[0]
            assert sum(2-a[1]-a[3] for a in all_nodes)==balance(w)
            if balance(w)>=0:
                assert sum(a[3] for a in all_nodes)<=len(all_nodes)
                admissible+=1
                records.add((f[0],f[1]%f[0]))
    print('Positive words',seen)
    print('Spare roots',spare)
    print('Nonnegative balance among spare roots',admissible)
    print('Distinct count and residue pairs',len(records))


if __name__=='__main__':
    assert __debug__
    main()
