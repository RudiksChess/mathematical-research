"""Check common endpoints and the first reversed coefficient distinguishing each pair."""
from collections import Counter
from itertools import combinations, product
from math import prod

from middle_power import Q, join, tight
from small import unit
from completion_attack import Table, reset

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def separated(y, gap):
    assert y[-1] == max(y) and y.count(y[-1]) == 1
    y = tuple(a + max(gap) for a in y)
    return y + gap + (y[-1],)*2


def padded(w, a):
    return join(w, unit(a), 1)


def finish(w, k):
    freq = Counter(Counter(w).values())
    d = max(5, freq[2]+3)
    d += 1-d%2
    left = k-d-freq[3]-1-freq[1]
    assert left >= 0, (k,left)
    if left % 2:
        w = join(w, (1,1), 1)
    for _ in range(left//2):
        w = padded(w,1)
    for _ in range(d-Counter(Counter(w).values())[2]):
        w = Q(w)
    singles = sorted(x for x,n in Counter(w).items() if n == 1)
    doubles = sorted(x for x,n in Counter(w).items() if n == 2)
    b = 1+len(singles)%2
    assert doubles[-2] > max(singles)
    w += tight(singles+doubles[b:-1])+tight(singles+doubles[:b])+(doubles[-1],)
    v = w+(max(w)+1,)*3
    assert len(v)==3*k and set(Counter(v).values()) == {3}
    return v


def build(k, gaps, primes, total_t, pars):
    # Each recorded delay is the first reversed index affected by this choice.
    pars = iter(pars)
    delays = []

    def raw(g):
        w = separated(padded(unit(next(pars)),1),g)
        delays.append(len(w))
        return w

    def modify(w):
        w = Q(padded(w,next(pars)))
        delays.append(len(w)-1)
        return w

    slack = len(gaps)+len(primes)-2-total_t
    assert slack >= 0
    passive = [Q(unit(p-1)) for p in primes]
    free = [modify(raw(g)) for g in gaps[2 if slack else 0:]]
    if slack == 0:
        pieces = free+passive
        w = pieces.pop(0)
    else:
        if len(gaps)==1:
            core = separated(padded(passive.pop(0),1),gaps[0])
        else:
            core = separated(padded(raw(gaps[0]),next(pars)),gaps[1])
            delays.append(len(core))
        pieces = free+passive
        for _ in range(slack-1):
            gap = padded(core,next(pars))
            delays.append(len(gap)+1)
            core = separated(padded(pieces.pop(0),1),gap)
        gap = padded(core,next(pars))
        delays.append(len(gap)+1)
        w = separated(unit(next(pars)),gap)
        delays.append(len(w))
        w = modify(w)
    assert len(pieces)==total_t+1
    for p in pieces:
        w = join(w,p,1)
    for _ in range(total_t):
        w += (max(w)+1,)
    assert next(pars,None) is None
    assert all(i<j for i,j in zip(delays,delays[1:])),delays
    return finish(w,k),delays


def check(k, gaps, primes, boxes):
    t = sum(g[2] for g in gaps)
    h = prod(g[1] for g in gaps)*prod(primes)
    s = len(gaps)+len(primes)-2-t
    assert len(boxes)==2*len(gaps)+s
    records = []
    endpoints = None
    for pars in product(*boxes):
        v,delays = build(k, [g[0] for g in gaps], primes, t, pars)
        c1,c2,c3 = (Table(v,m).all_cuts() for m in (1,2,3))
        assert (c1[0],c2[0],c3[0]) == (1,0,h)
        if endpoints is None:
            endpoints = c1,c3
        assert endpoints == (c1,c3)
        records.append((pars, delays, c2[::-1]))
        reset()
    depth = 0
    for (p,d,x),(q,e,y) in combinations(records,2):
        j = next(j for j in range(len(p)) if p[j]!=q[j])
        first = next(i for i in range(len(x)) if x[i]!=y[i])
        assert first == min(d[j],e[j]),(p,q,d,e,first)
        depth = max(depth,first)
    print("K",k,"H",h,"gaps",len(gaps),"slack",s,"parameters",len(boxes),
          "distinct records",len(records),"last first difference",depth)


if __name__ == "__main__":
    a = ((1,),3,0)
    b = ((3,2,1,4,4),16,1)
    two = (1,3)
    check(26,[a],[2],[two]*2)
    check(32,[a],[2,2],[two]*3)
    check(39,[a],[2,2,2],[two]*4)
    check(38,[a,a],[],[two,two,(11,13),two])
    check(43,[a,a],[2],[two]*5)
    check(55,[b],[2,2,2],[two]*3)
    check(59,[a,b],[2,2],[two]*5)
    # A modified block inside a repeated full step and one with odd passive prime.
    check(72,[a,a,a],[2],[two,(1,),(11,13),(1,),two,(1,),two,(1,)])
    check(39,[a],[5,2],[two]*3)
