"""Binary trees with unary lifts and small leaves. Count shifts separately."""
from collections import Counter, defaultdict
from math import gcd, isqrt
from wordcheck import above, fresh, tight, polynomial, word, series, count, cut


if not __debug__:
    raise SystemExit("Enable assertions")

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def join(u,v):
    u=above(u,v)
    return u+v+fresh(u)

def census(B):
    # An element is a polynomial, its constructed witness, and its number of binary forks.
    bins=defaultdict(list)
    for j in range(2,9):
        v=tight(j)
        bins[j].append(([0,0]+[1]*j,v+fresh(v),0))
    previous=[]
    def extend(g,w,f):
        h=sum(g)
        d=sum(j*x for j,x in enumerate(g))
        for s in range(6):
            if d+s*h>B: break
            for a in ((0,) if s==0 else (1,) if s==1 else (0,1)):
                q=polynomial(g,(),a,s)
                assert sum(q)==d+s*h
                v=word(w,(),a,s)
                if 2*(d+s*h)>B:
                    yield d+s*h,q,v,f
                else:
                    bins[d+s*h].append((q,v,f))
    for h in range(2,B+1):
        for g,w,f in bins.pop(h,[]):
            yield h,g,w,f
            if 2*h>B: continue
            yield from extend(g,w,f)
            if 8*h>B: continue
            previous.append((h,g,w,f))
            for k,q,v,j in previous:
                if 4*h*k>B: break
                yield from extend(mul(g,q),join(w,v),1+f+j)

def run(X):
    B=X//4
    print("X",X,"B",B)
    isp=bytearray([1])*(2*X+1)
    for p in range(2,isqrt(2*X)+1):
        if isp[p]:
            isp[p*p::p]=bytes((2*X-p*p)//p+1)
    raw=Counter()
    keys=set()
    roots=set()
    hits=Counter()
    byrow=defaultdict(dict)
    for h,g,w,f in census(B):
        raw['all']+=1
        if f<2: continue
        raw['forks']+=1
        d=sum(j*x for j,x in enumerate(g))
        if gcd(h,d)!=1 or h**6<=X**5: continue
        e=sum((j*(j+1)//2)*x for j,x in enumerate(g))
        K=2*h*e-d*(d+h)
        for s in range(max(0,(X-d)//h+1),(2*X-d)//h+1):
            p=d+s*h
            if p**5>=h**6: break
            if s==1: continue
            raw['trials']+=1
            keys.add((h,K))
            rec=(h,K,d%h,p)
            if rec in roots: continue
            roots.add(rec)
            if not isp[p]: continue
            off=(e+s*d+(s*(s+1)//2)*h)%p
            assert (2*h*off-K)%p==0
            if not off: continue
            hits[p,off]+=1
            byrow[p].setdefault(off,(w,s,h))
    print('counts',sorted(raw.items()))
    print('keys',len(keys),'trials after reduction',len(roots))
    print("distinct normalized records",len({k[:3] for k in roots}))
    print('hits',sum(hits.values()),'pairs',len(hits),'rows',len(byrow),
          'second moment',sum(x*x for x in hits.values()))
    print('offsets per occupied row',sorted(Counter(map(len,byrow.values())).items()))
    p=min(byrow,key=lambda p:(-len(byrow[p]),p))
    print('largest row',p)
    for off,(w,s,h) in sorted(byrow[p].items()):
        if s: w=join(w,tight(s))
        assert max(Counter(w).values())<=2 and count(w,False)>0
        a,b,c=series(w,3)
        assert a==h and b==p and c%p==off
        cut.cache_clear()
        count.cache_clear()
        print(h,off,'length',len(w))
if __name__=='__main__':
    for n in (16,17,18):
        run(2**n)
