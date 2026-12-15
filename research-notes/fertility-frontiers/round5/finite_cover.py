"""Constructive finite cover for the tortoise count. Python 3.9+.

This file imports no code from a repository. Run without -O.
"""
from collections import Counter, defaultdict
from functools import cache
from math import gcd, prod
import sys

POWERS = (64, 81, 25, 49, 11, 13, 17)
MOD = prod(POWERS)
LOW, HIGH = 200, 30000


def product(x, y, size):
    assert min(len(x),len(y)) >= size
    return tuple(sum(x[j]*y[i-j] for j in range(i+1)) for i in range(size))


def lift(x, k, size):
    """Prefix for a lift after a shift by z^k."""
    assert k >= 0 and len(x) >= size+1
    z = [1]
    for j in range(1,size+1):
        z.append(z[-1]*(k+j-1)//j)
    w = product(x,z,size+1)
    return tuple(sum(w[1:i+2]) for i in range(size))


def generate():
    """Map each covered (t, residue) to one construction tree."""
    states = defaultdict(dict)
    recipes = defaultdict(dict)

    def add(x, tree):
        t, d = x[:2]
        if MOD%t == 0 and gcd(t,d) == 1:
            recipes[t].setdefault(d%t,tree)
        if d <= HIGH:
            states[t].setdefault(x,tree)

    add(tuple(range(1,HIGH.bit_length()+3)),1)
    for a in range(1,HIGH+1):
        for x, left in states[a].items():
            d = x[1]
            for k in range((HIGH-d)//a+1):
                t = d+k*a
                # Heuristic pruning only. No exhaustiveness claim is needed.
                if MOD%t and (t>HIGH//3 or d>HIGH//3):
                    continue
                size = (HIGH//t).bit_length()+1
                add(lift(x,k,size),('L',left,k))
            if a == 1:
                continue
            for b in range(2,min(a,HIGH//d)+1):
                t = a*b
                for y, right in states[b].items():
                    if d*b+a*y[1] <= HIGH:
                        size = (HIGH//t).bit_length()+1
                        add(product(x,y,size),('P',left,right))

    # More products can be formed knowing just the first two entries.
    keys = sorted(recipes)
    for a in keys:
        for b in keys:
            t = a*b
            if b>a or t>HIGH:
                break
            if b<2 or MOD%t or gcd(a,b)>1:
                continue
            for u, left in recipes[a].items():
                for v, right in recipes[b].items():
                    recipes[t].setdefault((u*b+v*a)%t,('P',left,right))
    return {t:r for t,r in recipes.items() if t>=LOW}


def recheck(tree, size=2):
    """Re-evaluate each tree from its leaves using a different shift recurrence."""
    if tree == 1:
        return tuple(range(1,size+1)),1
    op,left,right = tree
    if op=='P':
        x,n = recheck(left,size)
        y,m = recheck(right,size)
        return product(x,y,size),n+m+1
    assert op=='L' and right >= 0
    x,n = recheck(left,size+1)
    # Coefficients of z^{k+1} X minus X(0) z, starting at degree one.
    from math import comb
    y = tuple(sum(comb(right+i-j,right)*x[j] for j in range(i+1))-x[0]
              for i in range(1,size+1))
    return y,n+right+1


def verify(recipes):
    maximum, slack = 0,0
    for t, row in recipes.items():
        assert LOW <= t <= HIGH and MOD%t == 0
        for u, tree in row.items():
            (a,d),n = recheck(tree)
            assert a==t and d%t==u
            maximum = max(maximum,d)
            slack = max(slack,n+1-d//t)
    print('Rows, residues, maximal D, maximal overhead ceiling',
          len(recipes),sum(map(len,recipes.values())),maximum,slack)
    survivors = [0]
    m = 1
    for a in POWERS:
        assert gcd(m,a)==1
        checks = sorted((t for t in recipes if m*a%t==0 and m%t),
                        key=lambda t:-len(recipes[t])/t)
        survivors = [n for v in survivors for n in range(v,v+m*a,m)
                     if gcd(n,a)==1 and not any(n%t in recipes[t] for t in checks)]
        m *= a
        print(m,len(survivors))
    assert not survivors


def materialize(tree):
    """Construct an actual word whose greatest letter is a singleton."""
    if tree == 1:
        return (1,)
    op,l,r = tree
    x = materialize(l)
    if op=='P':
        y = materialize(r)
        return tuple(i+max(y) for i in x)+y+(max(x)+max(y)+1,)
    b = max(x)
    k = r//2
    return tuple(range(b+k,b,-1))+x+(b,)*(r%2)+tuple(range(b+k+1,b+2*k+2))


def complete(w):
    """Double every singleton via a tight word and two fresh top letters."""
    singles = sorted(a for a,v in Counter(w).items() if v==1)
    if len(singles)%2==0:
        singles = [0,0]+singles
    def tight(letters):
        if len(letters) <= 2:
            return tuple(letters)
        return (letters[-2],)+tight(letters[:-2])+(letters[-1],)
    m=max(w)+1
    return (m,)+w+(m,)+tight(singles)+(m+1,m+1)


def direct(w):
    @cache
    def rec(i,j):
        if i==j:
            return 1
        a=w[j-1]
        if max(w[i:j])!=a:
            return 0
        return sum(rec(i,k)*rec(k,j-1) for k in range(i,j) if a not in w[k:j-1])
    return rec(0,len(w))


def test(recipes):
    found = 0
    for t,row in sorted(recipes.items()):
        for tree in row.values():
            (a,d),n=recheck(tree)
            if n>28:
                continue
            k=found%5
            word=materialize(('L',tree,k))
            w=complete(word)
            assert len(word)==n+k+1
            assert set(Counter(w).values())=={2}
            assert direct(word)==direct(w)==d+k*a
            found+=1
            if found==30:
                print('Direct checks passed',found)
                return
    raise AssertionError('sample too small')


if __name__=='__main__':
    if not __debug__:
        sys.exit('Run with assertions enabled')
    r = generate()
    verify(r)
    test(r)
