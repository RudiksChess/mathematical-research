"""End-to-end prime-row replay of the transfer, including a T-zero factor."""
from transfer_check import attach, leading
from pathlib import Path
from collections import Counter
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round5'))
from rectangle import count, binary, lift, wrap, tight, shared, prime


def join(a,b):
    high=tuple(x+max(b)-min(a)+1 for x in a)
    return lift(high+b)


def complete(u):
    singles=sorted(x for x,n in Counter(u).items() if n==1)
    if len(singles)%2==0:
        singles=[min(u)-1]*2+singles
    x=max(u)+1
    w=(x,)+u+(x,)+tight(singles)+(x+1,)*2
    assert set(Counter(w).values())=={2}
    return w


def main():
    a=(5,6,7,4,3,8,8,2,1,9,9,10)
    assert (count(a,True),binary(a,True),count(a,False),leading(a)[0])==(44,271,0,1)
    repaired=attach(join((1,),a),(1,2))
    assert count(repaired,True)==44*5 and count(repaired,False)>0
    h=44*5*13
    d=(271+2*44)*(5*13)+14*(44*13)+62*(44*5)
    seed=lift(wrap((1,2),4))
    assert count(seed,True)==13 and binary(seed,True)==62
    budget=16
    while not prime(d+h*budget):
        budget+=1
    p=d+h*budget
    print('prime',p,'product',h,'initial binary sum',d,'budget',budget)
    print('wraps filler length H T')
    values=set()
    for k in range((budget-2)//2+1):
        c=budget-2*k
        u=join(repaired,shared(seed,k))
        filler=list(range(1,c))
        if len(filler)%2==0:
            filler[0]=filler[1]
        u=join(u,tight(filler))
        w=complete(u)
        result=count(w,False)
        assert (count(u,True),binary(u,True),count(u,False))==(h,p,result)
        assert count(w,True)==p and result==count(repaired,False)*(13+4*k)
        assert result not in values
        values.add(result)
        print(k,c,len(w),p,result)
        count.cache_clear()
    print('distinct values',len(values))


if __name__=='__main__':
    main()
