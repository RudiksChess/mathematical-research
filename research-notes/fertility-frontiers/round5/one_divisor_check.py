"""Verify each assembly operation by direct inverse cuts on short examples."""
from collections import Counter
from functools import cache
from one_divisor import evaluate


def materialize(tree):
    if tree==1:
        return (1,)
    op,t,k=tree
    x=materialize(t)
    if op in ('J','S'):
        y=materialize(k)
        if op=='J':
            return tuple(i+max(y) for i in x)+y+(max(x)+max(y)+1,)
        v=max(x)+max(y)+2
        return (v-1,)+tuple(i+max(y) for i in x)+(v,)+y[:-1]+(v,v+1)
    r=k if op!='B' else k-3-(k==4)
    if r==1:
        assert t==1
        x=(1,1)
    while r>=2:
        a=max(x)+1
        x=(a,)*(1+r%2)+x+(a+1,)
        r-=2+r%2
    u=max(x)+1
    if op=='B':
        return (u+1,)*(1+(k==4))+(u,)+x+(u+2,u+2,u+3)
    if op=='C':
        return (u+1,u)+x+(u,u+2,u+2)
    return x+(u,)


@cache
def count(w,hare):
    if not w:return 1
    if max(w)>w[-1]:return 0
    return sum(count(w[:i],hare)*count(w[i:-1],hare)
               for i in range(len(w)) if w[-1] not in (w[:i] if hare else w[i:-1]))


@cache
def weak(w,j):
    if j==0:return count(w,True)
    return sum(count(w[:i],True)*weak(w[i:],j-1) for i in range(len(w)+1))


def check(tree):
    x,n,kind=evaluate(tree,4)
    w=materialize(tree)
    assert len(w)==n and max(Counter(w).values())<=2,(tree,w,n)
    assert count(w if kind=='U' else w[:-1],False)==1
    assert tuple(weak(w,i) for i in range(4))==x


if __name__=='__main__':
    units=[1,('B',1,3),('C',1,0),('C',1,1),('J',('B',1,5),('C',1,2))]
    tests=0
    for u in units:
        for k in (0,2,3,4,5,6):
            check(('S',u,('L',u,k)))
            check(('J',u,('C',u,k)))
            check(('B',u,k+3))
            tests+=3
    print('Recipe checks',tests)
