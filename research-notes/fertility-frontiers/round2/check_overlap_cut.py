"""Check closure, factorization and quantitative inequalities on normalized words, all multiplicities."""
from collections import Counter
import sys
from check_seven import run, words

def profiles(n):
    if n == 0:
        yield ()
    for head in range(1,n+1):
        for tail in profiles(n-head):
            yield (head,)+tail

def norm(w):
    r = {v:i+1 for i,v in enumerate(sorted(set(w)))}
    return tuple(r[x] for x in w)

def check_factor(w, counts):
    n=len(w)
    values={(i,j):counts[norm(w[i:j])] for j in range(1,n+1) for i in range(j)}
    def cutpoly(start,end):
        dp={start:[1]}
        for j in range(start+1,end+1):
            dp[j]=[0]*(j-start+1)
            for i in range(start,j):
                for r,v in enumerate(dp[i]):
                    dp[j][r+1]+=v*values[i,j]
        return dp[end]
    i=0
    product=[1]
    while i<n:
        j=max(j for j in range(i+1,n+1) if values[i,j])
        factor=cutpoly(i,j)
        nxt=[0]*(len(product)+len(factor)-1)
        for a,u in enumerate(product):
            for b,v in enumerate(factor):
                nxt[a+b]+=u*v
        product=nxt
        i=j
    assert product==cutpoly(0,n),w

def trial(size, eq, counts):
    total = pos = 0
    for profile in profiles(size):
        for x in words(list(profile)):
            counts[run(x,eq)] += 1
    for profile in profiles(size):
        for w in words(list(profile)):
            total += 1
            check_factor(w, counts)
            f=counts[w]
            if f:
                pos+=1
                if not eq:
                    balance=sum((x<y)-(x>y) for x,y in zip(w,w[1:]))
                    assert f>=2**balance
                    if size>=4 and profile[-1]==2:
                        assert f>=2**(balance+1)
                    if size>=2:
                        n2=sum(counts[norm(w[:i])]*counts[norm(w[i:])] for i in range(1,size))
                        assert 2*n2>=f
            else:
                longest=max(i for i in range(1,size) if counts[norm(w[:i])])
                assert all(not counts[norm(w[i:])] for i in range(1,longest)),w
    print('tortoise' if eq else 'hare', size,total,pos,flush=True)

if __name__=='__main__':
    for mode in (False,True):
        counts = Counter()
        for n in range(1,int(sys.argv[1] if len(sys.argv)>1 else 7)+1):
            trial(n,mode,counts)
