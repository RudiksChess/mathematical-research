"""Falsify the linear reduction lemmas on small inputs by direct simulation.

Standard library only. Put check_thirteen.py beside this file.
Finite search records beyond these bounds use the joint manuscript's
separate diagonal and middle block scripts.
"""
from collections import Counter
import sys
from check_thirteen import profiles, arrangements, run, norm, delta, split


def prime(p):
    return p>=2 and all(p%d for d in range(2,int(p**.5)+1))


def inputs(n):
    for profile in profiles(n):
        yield from arrangements(list(profile))


def check(n,h,t):
    total=Counter()
    for w in inputs(n):
        h[run(w,False)] += 1
        t[run(w,True)] += 1
    for w in inputs(n):
        total['all'] += 1
        f=h[w]
        if f:
            total['positive'] += 1
            b=split(w,h)
            expected=n-1+delta(w)
            if f>=3 and b<3*expected-8:
                raise AssertionError(('third bound',w,b,expected))
            if f==4 and delta(w)==2 and b%4:
                raise AssertionError(('dyadic residue',w,b))
            if f>=2 and b<2*expected-4:
                raise AssertionError(('strong bound',w,b,expected))

            if n==2 and w[0]<w[1]:
                expected-=1
            elif f==2 and delta(w)>=1:
                expected+=1
            if b<expected:
                raise AssertionError(('length',w,b,expected))
        if delta(w)==1 and t[w]>n:
            raise AssertionError(('balance one',w,t[w]))
        if t[w]<=0:
            continue
        for i in range(n-1):
            if i and w[i-1]<=w[i]:
                continue
            for j in range(i+1,n):
                if h[norm(w[i:j])]!=1 or h[norm(w[i:])]:
                    continue
                q=w[j:]
                p=h[norm(q)]
                if not prime(p):
                    continue
                if i:
                    raise AssertionError(('prefix, full Q',w,i,j))
                if p==t[w]:
                    raise AssertionError(('possible new diagonal',w,i,j))

    # Full prefix condition, now using all possible P (including those
    # for which T(PFQ) itself vanishes).
    for w in inputs(n):
        for j in range(1,n):
            p=h[norm(w[j:])]
            if not prime(p):
                continue
            for i in range(j):
                if i and w[i-1]<=w[i]:
                    continue
                if h[norm(w[i:j])]!=1 or h[norm(w[i:])]:
                    continue
                if i:
                    total['prefix'] += 1
                    for k in range(j+1,n+1):
                        if t[norm(w[:k])] > 0:
                            raise AssertionError(('prefix',w,i,j,k))
                else:
                    total['FQ'] += 1
    print(n,*(total[k] for k in ('all','positive','prefix','FQ')),sep=' | ',flush=True)


if __name__=='__main__':
    h,t=Counter(),Counter()
    print('length | inputs | b bounds | PFQ cases | FQ cases')
    for n in range(1,int(sys.argv[1] if len(sys.argv)>1 else 7)+1):
        check(n,h,t)
