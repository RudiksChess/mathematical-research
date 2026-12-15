"""Check repeated and composite seeds, label recovery and shared congruences."""
import sys
from itertools import combinations, product
from collections import Counter
from math import prod, gcd
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round5'))
from heights import build
from rectangle import count, binary, constants, prime


def ad(labels):
    A=prod(labels)
    return A,sum(A//a*constants(a)[0] for a in labels)


def witnesses():
    cases = ((5,5),(9,11),(5,13,5,13),(11,15,17),(5,9,13,17),(13,13,13,13))
    for labels in cases:
        A,D=ad(labels)
        ts=set()
        n=D+A*(2*len(labels)+3)
        for ks in product(range(2),repeat=len(labels)):
            qs=[a+4*k for a,k in zip(labels,ks)]
            t=prod(qs)
            u,w=build(labels,qs,3+2*(len(labels)-sum(ks)))
            assert max(Counter(u).values())<=2 and set(Counter(w).values())=={2}
            assert (count(u,True),binary(u,True),count(u,False))==(A,n,t)
            assert (count(w,True),count(w,False))==(n,t)
            count.cache_clear()
            ts.add(t)
        print('labels',labels,'H',n,'products',len(ts))


def recovery():
    # Include different assignments of the same cofactors and shared prime powers.
    hs=[11,13,17,19]
    us=[1,3,5,7,9]
    tuples=[]
    for h,j in combinations(hs,2):
        for u,v in product(us,repeat=2):
            if gcd(u,v)>1:
                continue
            A,D=ad((h*u,j*v))
            assert gcd(A,D)==1
            tuples.append((A,D,((h,u),(j,v))))
    largest=max(t[0] for t in tuples)
    bs=[b for b in range(largest+1,largest+400) if prime(b)][:5]
    assert len(bs)==5
    events=[]
    for b in bs:
        seen=set()
        for A,D,hupairs in tuples:
            n=(b*D+A*constants(b)[0])%(A*b)
            assert 4*n%b==A
            for h,u in hupairs:
                assert (b*(A//h)*pow(4*n,-1,h))%h==u
            assert (A,n) not in seen
            seen.add((A,n))
            events.append((A,b,D,n))
    categories=Counter()
    for (A,b,D,n),(C,f,E,m) in combinations(events,2):
        g=gcd(A,C)
        actual=(n-m)%gcd(A*b,C*f)==0
        predicted=(b!=f and (b*D-f*E)%g==0)
        assert actual==predicted
        categories['same b' if b==f else 'coprime' if g==1 else
                   'shared compatible' if actual else 'shared incompatible']+=1
    assert len(categories)==4
    print('tuples',len(tuples),'products',len(set(t[0] for t in tuples)))
    print('events',len(events),'pairs',sum(categories.values()),dict(sorted(categories.items())))


def squarefree():
    for labels in [(5,),(5,13),(5,13,17)]:
        P,D=ad(labels)
        for v in (1,2,4):
            # Small residuals to check the congruences, independent of asymptotic scale.
            m=v*D%P
            while m<6 or m%4!=2 or any(m%(i*i)==0 for i in range(2,int(m**.5)+1)):
                m+=P
            n=P**(v-1)*m
            A,E=ad(labels*v)
            assert E==v*P**(v-1)*D and A==P**v
            assert (n-E)%A==0 and gcd(P,m)==1
            print('P',P,'v',v,'m',m,'n',n)


if __name__=='__main__':
    witnesses()
    recovery()
    squarefree()
