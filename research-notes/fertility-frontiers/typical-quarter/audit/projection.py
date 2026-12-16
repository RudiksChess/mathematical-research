"""Finite tests supplementing audit/projection.md. Python 3.9 or later."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import log

if not __debug__:
    raise SystemExit("Enable assertions")


def shell():
    p, J = 5, 3
    n = p**J
    def legal(x,s):
        return (s-x)%3 and (s+x)%7
    total=0
    weights=set()
    for x in range(4):
        lifts={r:[s for s in range(8*n+r,16*n,pow(p,J)) if legal(x,s)] for r in range(n)}
        for r,L in lifts.items():
            assert L
            weights.add(len(L))
        for w,a,b in product(range(1,J),[0,1,17],range(n)):
            if (a-b)%p==0:
                continue
            probs=Counter()
            M=p**(J-w)
            ring=[r for r in range(n) if (r-b)%p**w==0 and (r-b)%p**(w+1)]
            for r in ring:
                for s in lifts[r]:
                    t=(b-s)//p**w*pow(a-s,-1,M)%M
                    assert (a-b)*t*pow(1-p**w*t,-1,M)%M==(b-r)//p**w%M
                    probs[t]+=Q(1,len(ring)*len(lifts[r]))
            assert probs=={i:Q(1,len(ring)) for i in range(M) if i%p}
            total+=1
    assert len(weights)>1
    print("conditional slope tests with nonconstant lift counts",total)


def prefix():
    p,n=3,5
    data=[(i,(i*i+7*i)%89) for i in range(p**n) if i%7!=2]
    N=len(data)
    pre=[Counter(x%p**i for x,y in data) for i in range(n+1)]
    cond=[Counter((x%p**i,y) for x,y in data) for i in range(n+1)]
    info=lambda a,b:log(a/b,p)
    for t in range(20):
        threshold=t/4.
        cost1=cost2=overshoot=0
        for x,y in data:
            maxjump=0
            for i in range(n):
                s,v=x%p**i,x%p**(i+1)
                jump=info(pre[i][s],pre[i+1][v])
                maxjump=max(jump,maxjump)
                if info(N,pre[i][s])<=threshold:
                    cost1+=info(cond[i][s,y],cond[i+1][v,y])
                    cost2+=jump
            overshoot+=maxjump
        assert cost1<=cost2+1e-8 and cost2<=N*threshold+overshoot+1e-8
    print("stopped conditional information tests",20)


def rectangles():
    k,p,n,W=4,3,5,7
    X=[tuple((i**(j+1)+j*i//4+7*j*j)%p**n for j in range(k+1))
       for i in range(203)]
    @lru_cache(None)
    def entropy(q):
        r=tuple(p**min(n,max(0,x)) for x in q)
        sizes=Counter(tuple(v%m for v,m in zip(z,r)) for z in X)
        return sum(c*log(len(X)/c,p) for c in sizes.values())/len(X)
    def inc(q,i,h=1):
        return q[:i]+(q[i]+h,)+q[i+1:]
    delta=lambda q,i:entropy(inc(q,i))-entropy(q)
    count=0
    for i,l in product(range(k+1),[(0,)*5,(3,-1,7,2,-2),(0,-7,-13,2,3)]):
        for w in range(1,W+1):
            for b in range(-i*w-l[i],-i*w-l[i]+n):
                q=tuple(b+j*w+l[j] for j in range(k+1))
                first=delta(q,i)
                changes=0
                for j in range(k+1):
                    if i==j: continue
                    new=inc(q,j,j-i)
                    change=delta(new,i)-delta(q,i)
                    assert change*(i-j)>=-1e-12
                    changes+=change
                    q=new
                    count+=1
                assert abs(delta(q,i)-first-changes)<1e-12
                assert q==tuple(b-i+j*(w+1)+l[j] for j in range(k+1))
    print("mixed rectangle signs and reindexing tests",count)


if __name__=="__main__":
    shell()
    prefix()
    rectangles()
