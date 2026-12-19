"""Construct words from §3, then use an unrelated first/last-pivot recursion."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from fractions import Fraction
from math import prod, gcd
import sys

def excess(a):
    return Fraction(1-a*a, 4*a)

def params(s, I):
    P = s * prod(I)
    C = P*(1 - Fraction(s+1, 2) + Fraction(1,s) + sum(map(excess,I)))
    assert C.denominator == 1 and gcd(P,int(C))==1
    return P, int(C)

def make(k,s,I,steps,extra=0,odd=False):
    # Labels use consecutive positive integers before ranking.
    pool=iter(range(1,10**7))
    def fresh(): return [next(pool)]
    def tight(b):
        assert b>=2
        w=fresh()*(2 if b%2 else 1)
        while len(w)<b-1: w=fresh()+w+fresh()
        return w
    def prefix(h):
        if h==3: return fresh()+fresh()
        q=tight(h-3)
        return fresh()+fresh()+q+fresh()
    def special(b):
        Q=tight(b-3)
        x,y=fresh(),fresh()
        return y+x+Q+fresh()*2
    I=sorted(I)
    V=[]
    free=I[:len(I)-k+2]
    assert free
    for a in free:
        v=prefix((a+1)//2)+fresh()
        for _ in range(steps[a]):
            v=v[-1:]+v+fresh()
        V=v+V+fresh() if V else v
    if k==2:
        V=special(s)+fresh()+V+fresh()
        q=tight(2+extra)
        V=q+V+fresh()
        singles=sorted(x for x,c in Counter(V).items() if c==1)
        C=[singles.pop(0)] if len(singles)%2 else [0,0]
        for a,b in zip(singles[::2],singles[1::2]): C=[a]+C+[b]
        x=fresh()
        W=x+V+x+C+fresh()*2
        N=len(V)
    else:
        F=special(s-k)
        a,*tail=I[len(free):]
        B=prefix((a+1)//2-k)
        rest=[prefix((x+1)//2)[:-1] for x in tail]
        low=Counter(V+F+B+sum(rest,[]))
        assert max(low.values())<=2
        rows=[[a]*(k-c) for a,c in low.items()]
        rows.extend(fresh()*k for _ in range(2+extra))
        if odd: rows[-2:]=[rows[-2][:1],rows[-2][1:]]
        e1,e2,e3=[fresh()*k for _ in range(3)]
        R=fresh()*k
        ys=[fresh() for _ in rows]
        for x,y in zip(rows,ys): R+=x+y
        z2,z1,h,v,m=[fresh() for _ in range(5)]
        roots=ys+[z2,z1]
        C=e3+e2+roots[0]+e1+roots[1]
        for y,r in zip(ys,roots[2:]): C+=y*(k-2)+r
        X=R+V+h+C+v+z1*(k-1)+F+h+v+z2*(k-1)+B+h+v
        for y in rest: X+=y+h+v
        N=len(X)
        W=X+m*k
        assert N//k==2*len(rows)+8-int(odd)
    assert set(Counter(W).values())=={k}
    P,C=params(s,I)
    t=2**(k-2)*prod(a+4*steps[a] for a in free)
    return tuple(W),(C+P*N,t)

def count(w,hare):
    """Only binary inversion with pivot restrictions. No series or block rules."""
    @lru_cache(None)
    def inv(a,b):
        if b-a<=1:return 1
        x=w[b-1]
        if max(w[a:b])!=x:return 0
        total=0
        if hare:
            for i in range(a,b):
                left=inv(a,i)
                if left: total+=left*inv(i,b-1)
                if w[i]==x:break
        else:
            for i in range(b-1,a-1,-1):
                right=inv(i,b-1)
                if right: total+=right*inv(a,i)
                if i>a and w[i-1]==x:break
        return total
    return inv(0,len(w))

def direct(w,hare):
    if not w:return ()
    m=max(w)
    i=w.index(m) if hare else len(w)-1-w[::-1].index(m)
    return direct(w[:i],hare)+direct(w[i+1:],hare)+(m,)

def main():
    if not __debug__: raise RuntimeError("run without -O")
    sys.setrecursionlimit(20000)
    tests=0
    for seed in [(0,0,1,1,2,2),(0,0,0,1,1,1),(0,0,0,1,1,2,2)]:
        words=set(permutations(seed))
        for hare in (True,False):
            observed=Counter(direct(w,hare) for w in words)
            for w in words:
                assert observed[w]==count(w,hare)
                tests+=1
    print("checked binary inverse against direct sorting:",tests)
    for k,I in [(2,[5,11]),(3,[5,17]),(4,[5,19,23]),(5,[5,23,29,31]),(6,[5,23,29,31,37])]:
        for j in (0,2):
            w,pair=make(k,13,I,{a:j for a in I},extra=j,odd=bool(j))
            got=tuple(count(w,h) for h in (True,False))
            print(k,len(w),got,flush=True)
            assert pair==got
    # Same prime on multiple multiplicities, with multiple distinct counts.
    from math import isqrt
    I=[5,19,23]
    P,C=params(13,I)
    for N in range(336,750,12):
        n=C+P*N
        if all(n%d for d in range(2,isqrt(n)+1)): break
    else: raise AssertionError
    for k in (2,3,4):
        for j in (0,1):
            steps={a:j for a in I}
            _,(base,_)=make(k,13,I,steps)
            diff=(n-base)//P
            assert diff>=0
            if k==2: extra,odd=diff,False
            else:
                odd=bool((diff//k)%2)
                extra=(diff//k+int(odd))//2
            w,pair=make(k,13,I,steps,extra,odd)
            assert pair[0]==n
            got=tuple(count(w,h) for h in (True,False))
            assert pair==got,(k,pair,got)
            print("common prime", k,len(w),got,flush=True)
if __name__=='__main__': main()
