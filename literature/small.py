"""Finite overapproximation proof and witnesses for middle-small.md."""
from collections import Counter
from math import comb

from middle_power import Q, block, counts, clear, direct, join, tight

if not __debug__:
    raise SystemExit("Assertions must be enabled")

CAP = 11
INF = 4
G = [3,3,1]


def add(a,b):
    return [x+y for x,y in zip(a+[0]*len(b),b+[0]*len(a))]


def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def state(j,t,d,r,k=0):
    assert 0 <= d <= 2*j and r[0] > 0
    size = max(1,4-2*j+d)
    assert len(r) >= size
    return k,j,min(INF,t),d,tuple(min(x,CAP) for x in r[:size])


def lift(a,v):
    q = mul(a,[1,2,1])
    return q if v >= 1 else q[1:]


def double(a,v):
    p = mul(a,[1,3,3,1])
    q = lift(a,v)
    return add(p[max(0,2-v):],[0]*(1 if v<2 else 2)+mul(G,q))


def closure():
    # Constants x, xx, xxx and the seed 2122.
    seed = {state(0,0,0,[comb(i,k) for k in range(4)]) for i in range(3)}
    seed.add(state(1,0,1,[1,3,3,1]))
    while True:
        old = seed.copy()
        for f,j,t,d,a0 in old:
            a = list(a0)
            v = t+j-d
            assert v >= 0
            if t >= 1:
                for tm in ([t-1,t] if t == INF else [t-1]):
                    seed.add(state(j,tm,d-int(v==0),lift(a,v),f))
                    if j <= 1:
                        seed.add(state(j+1,tm,d+min(v,2),double(a,v),f))
            if j <= 1:
                seed.add(state(j+1,t,d,mul(a,G),f))
                if not f:
                    seed.add(state(j+1,t,d,mul(a,[2,1]),1))
            for g,k,s,e,b0 in old:
                if j+k > 2 or f+g>1:
                    continue
                b = list(b0)
                seed.add(state(j+k,t+s+1,d+e,mul(a,b),f+g))
                if t+j >= 1:
                    seed.add(state(j+k,t+s,d+e-int(v==0),mul(lift(a,v),b),f+g))
        print("states",len(seed),"by f",sorted(Counter(x[0] for x in seed).items()))
        if seed == old:
            return seed



Y = (2,1,2,2)
Z = (2,1,2)


def unit(a):
    assert a > 0
    w = (1,) if a%2 else (1,1)
    for _ in range((a-len(w))//2):
        w = join(w,(1,),1)
    return w


def six(m):
    if m in (0,2):
        return join(Q(Y) if m==0 else Y,Z,1)
    if m%2 == 0:
        u = unit(m//2-2)
        x = max(u)+3
        w = tuple(i+2 for i in u)+(2,x,1,x,x)
        return join(w,Z,1)
    u = unit((m-11)//2+1)
    a = tuple(i+max(u) for i in Z)+u
    x = max(a)+2
    return Q(a+(x,x-1,x,x))


def nine(m):
    if m==0:
        return join(Q(Y),Q(Y),1)
    if m==3:
        return join((2,2,1,1,2),Y,1)
    if m==8:
        return join(Q(join(Y,(1,1),1)),Y,1)
    j = 1 if m%2 else 2
    return join(Q(block(m-1-3*j,j)),block(1,2-j),1)


def finish(p,K,h):
    r = 1 if h==6 else 2
    L = K-8-r
    extra = L-sum(c==1 for c in Counter(p).values())
    assert extra >= 0
    if extra%2:
        p = join(p,(1,1),1)
    for _ in range(extra//2):
        p = join(p,(1,),1)
    assert sum(c==2 for c in Counter(p).values()) <= 5
    while sum(c==2 for c in Counter(p).values()) < 7:
        p = Q(p)
    freq = Counter(p)
    singles = sorted(x for x,c in freq.items() if c == 1)
    doubles = sorted(x for x,c in freq.items() if c == 2)
    assert len(singles)==L and sum(c==3 for c in freq.values())==r
    i = 2 if len(singles)%2 else 1
    r1 = tight(singles+doubles[i:-1])
    r2 = tight(singles+doubles[:i])
    assert r1[-1] > max(r2)
    tail = r1+r2+(doubles[-1],)
    return p+tail+(max(p)+1,)*3


def verify(K,h):
    if h==6:
        targets = [0,2,6,8]+list(range(10,2*K-21))
    else:
        targets = [0,3,5]+list(range(7,K-7))
    ref = None
    for m in targets:
        w = finish(six(m) if h==6 else nine(m),K,h)
        assert set(Counter(w).values()) == {3} and len(w)==3*K
        assert tuple(counts(w,i) for i in (1,2,3)) == (1,m,h)
        records = tuple(direct(w,i,4) for i in (1,3))
        if ref is None:
            ref = records
        assert ref == records
        clear()
    print("K",K,"H",h,"witnesses",len(targets),"largest M",max(targets))


def results(states,h):
    f = 1 if h==6 else 0
    clipped = set()
    for d in range(4):
        row = set()
        for g,j,t,e,r in states:
            if (g,j,t,e)!=(f,2,1,d):
                continue
            coeff = [0]*(3-d)+list(r)
            row.add(min(CAP,sum(x*y for x,y in zip(coeff,[3,3,1]))))
        print("H",h,"deficit",d,"clipped M",sorted(row))
        clipped.update(row)
    return clipped


if __name__ == "__main__":
    for digits,h in (("212121333",4),("311132322444",8)):
        w = tuple(map(int,digits))
        assert tuple(counts(w,i) for i in (1,2,3)) == (1,0,h)
    print("Verified H=4 and H=8 with M=0")
    states = closure()
    assert results(states,6) == {0,2,6,8,10,11}
    assert results(states,9) == {0,3,5,7,8,9,10,11}
    for K in (18,19,22):
        for h in (6,9):
            verify(K,h)
