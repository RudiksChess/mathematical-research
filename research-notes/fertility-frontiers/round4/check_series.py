"""Direct validation against complete forward fibers and all nonempty cut counts."""
from collections import Counter, defaultdict
from math import comb
from pathlib import Path
import sys

from series import enumerate_states, value
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round3'))
from check_thirteen import profiles, arrangements, norm, run, delta


def direct(w, counts, limit):
    # The last slot is nonempty. Count ways to insert preceding empty slots.
    dp=[[0]*(len(w)+1) for _ in range(len(w)+1)]
    dp[0][0]=1
    for j in range(1,len(w)+1):
        for i in range(j):
            f=counts[norm(w[i:j])]
            if f:
                for k in range(1,i+2):
                    dp[j][k]+=f*dp[i][k-1]
    a=dp[-1]
    v=next(i-1 for i,z in enumerate(a) if z)
    c=[]
    for j in range(v,v+limit):
        b=sum(comb(j,k-1)*a[k] for k in range(1,len(a)))
        if b>limit:break
        c.append(b)
    return v,tuple(c),a


def check(limit,maxlen):
    h,t=Counter(),Counter()
    full=enumerate_states(limit,2*maxlen,False,False)
    filtered=enumerate_states(limit,maxlen,False,True)
    print('length words full-states filtered-states')
    for n in range(1,maxlen+1):
        for p in profiles(n):
            for w in arrangements(list(p)):
                h[run(w,False)]+=1
                t[run(w,True)]+=1
        actual=defaultdict(int)
        total=0
        for p in profiles(n):
            for w in arrangements(list(p)):
                total+=1
                i,x,a=direct(w,h,limit)
                j,y,b=direct(w,t,limit)
                if a[1]:
                    d=delta(w)
                    interior=a[2] if n>=2 else 0
                    assert 2*interior*2**max(0,-d) >= 2**max(0,d)*(2*n-2-d)
                if x and y:
                    actual[(i,x),(j,y)]|=1<<p.count(1)
        got,pruned=next(full),next(filtered)
        assert actual==got, (n, len(actual),len(got),list(actual.keys()-got.keys())[:2])
        def passed(a,b):
            if max(a[0],b[0])>maxlen-n+1:return False
            if value(a,a[0]+1,limit)>limit:return False
            u=b[1][0]
            return all(u%i for i in range(2,u)) or value(b,b[0]+1,limit)<=limit
        want={key:z for key,z in actual.items() if passed(*key)}
        assert want==pruned,(n,len(want),len(pruned))
        print(n,total,len(actual),len(pruned),flush=True)


if __name__=='__main__':
    check(17,7)
