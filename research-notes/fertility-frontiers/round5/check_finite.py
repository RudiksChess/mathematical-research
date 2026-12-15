"""Direct forward fibers for both maps, across all profiles of length at most eight."""
from collections import Counter
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round3'))
from check_thirteen import profiles, arrangements, run, delta, split


def check():
    rows = {p:set() for p in (2,3,5,7,11,13,17)}
    h,t = Counter(),Counter()
    print('length','inputs','positive_T','sharp_balances',sep='\t')
    for n in range(1,9):
        size = 0
        for profile in profiles(n):
            for w in arrangements(list(profile)):
                h[run(w,False)] += 1
                t[run(w,True)] += 1
                size += 1
        attained = set()
        total = 0
        for w in t:
            if len(w) != n:
                continue
            total += 1
            d = delta(w)
            assert 0<=d<n
            bound = comb(n+d,d)-(comb(n+d,d-1) if d else 0)
            assert t[w]<=bound
            if t[w]==bound:
                attained.add(d)
            if t[w]>1 and h[w]:
                p = 2*h[w]+split(w,h)
                if p in rows:
                    rows[p].add(t[w])
                if h[w] in rows and set(Counter(w).values())=={2}:
                    rows[h[w]].add(t[w])
        assert len(attained)==n
        print(n,size,total,len(attained),sep='\t')
    # At p=17 a reduced two-block root can still have full length ten.
    hh,tt = Counter(),Counter()
    for w in arrangements([2]*5):
        hh[run(w,False)] += 1
        tt[run(w,True)] += 1
    assert sum(hh.values()) == sum(tt.values()) == 113400
    for w,p in hh.items():
        if tt[w]>1 and p in rows:
            rows[p].add(tt[w])
    print('paired_length_10',sum(hh.values()),sep='\t')
    for p,v in rows.items():
        print('row',p,sorted(v),sep='\t')


if __name__=='__main__':
    check()
