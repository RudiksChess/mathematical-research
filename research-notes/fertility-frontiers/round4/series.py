"""Enumerate joint cut-series states for words with multiplicities at most two."""
from functools import lru_cache
from collections import defaultdict
import sys


def enumerate_states(limit, nmax, report=True, prune=True):
    # Each nonempty word gives a series represented by its valuation and
    # a tuple of positive coefficients. Terms exceeding the cap are implicit.
    # None represents the empty WORD only.
    singleton = (0,(1,)*limit)
    pair = (0,tuple(range(1,limit+1)))

    @lru_cache(100000)
    def ztimes(a):
        v,c=a
        out=[]
        s=0
        for x in c:
            s+=x
            if s>limit: break
            out.append(s)
        return v,tuple(out)

    @lru_cache(100000)
    def single(a):
        if a is None: return singleton
        v,c=ztimes(a)
        return (v-1,c) if v else (0,c[1:])

    @lru_cache(100000)
    def double(a):
        if a is None: return pair
        v,c=ztimes(a)
        # Coefficient i is C_(i+2) plus C_1 through C_i.
        out=[]
        acc=0
        for i in range(max(0,2-v),len(c)):
            if v+i>=3 and i>=2: acc+=c[i-2]
            x=c[i]+acc
            if x>limit: break
            out.append(x)
        return max(0,v-2),tuple(out)

    @lru_cache(200000)
    def mul(a,b):
        i,x=a
        j,y=b
        out=[]
        for k in range(min(len(x),len(y))):
            t=sum(x[h]*y[k-h] for h in range(k+1))
            if t>limit: break
            out.append(t)
        return i+j,tuple(out)

    def concat(a,b):
        v,c=mul(a,b)
        return v+1,c

    def valid(a):
        return a[0]<=nmax and bool(a[1])

    # Bits j indicate j unpaired letters (multiplicity one).
    @lru_cache(None)
    def matches(l,r):
        mask=0
        while l:
            i=(l & -l).bit_length()-1
            b=r
            while b:
                j=(b & -b).bit_length()-1
                for s in range(abs(i-j),i+j+1,2):
                    mask |= 1<<s
                b &= b-1
            l &= l-1
        return mask

    primes = {x for x in range(2,limit+1) if all(x%j for j in range(2,int(x**.5)+1))}
    def possible(h,t):
        if not valid(h) or not valid(t): return False
        if not prune: return True
        if len(h[1])<2 or h[1][0]+h[1][1]>limit: return False
        return (t[1][0]==1 or t[1][0] in primes or
                (len(t[1])>1 and t[1][0]+t[1][1]<=limit))

    words=[{(None,None):1}]
    heads=[{}]
    for n in range(1,nmax+1):
        # Heads end at their maximum. Tag records whether this maximum
        # occurs only once and cannot be matched with the suffix.
        pref=defaultdict(int)
        for (h,t),mask in words[n-1].items():
            a,b=single(h),single(t)
            if possible(a,b):
                pref[a,b,1]|=mask
        if n>=2:
            for (h,t),mask in words[n-2].items():
                a,b=double(h),ztimes(single(t))
                if possible(a,b):
                    pref[a,b,0]|=mask
            for i in range(n-2):
                for (h,t),mask in words[i].items():
                    a,b=single(h),single(t)
                    if not possible(a,b):continue
                    for (x,y),bits in words[n-2-i].items():
                        g=concat(a,single(x))
                        if not valid(g): continue
                        f=ztimes(mul(b,y))
                        if possible(g,f):
                            pref[g,f,0]|=matches(mask,bits)
        heads.append(pref)
        result=defaultdict(int)
        def keep(h,t,mask):
            if h[0]<=nmax-n+1 and t[0]<=nmax-n+1:
                result[h,t]|=mask
        for (h,t,k),mask in pref.items():
            keep(h,t,mask<<k)
        for i in range(1,n):
            for (a,b,k),mask in heads[i].items():
                for (x,y),bits in words[n-i].items():
                    if a[0]+x[0]>nmax-n or b[0]+y[0]>nmax-n:continue
                    g=concat(a,x)
                    if not valid(g): continue
                    f=concat(b,y)
                    if possible(g,f):
                        keep(g,f,matches(mask,bits)<<k)
        words.append(result)
        if report:
            print(n,len(pref),len(result),flush=True)
        yield result


def value(a,k,limit):
    v,c=a
    if k<v: return 0
    if k-v>=len(c):return limit+1
    return min(sum(c[:k-v+1]),limit+1)


if __name__=='__main__':
    lim=int(sys.argv[1])
    for i,states in enumerate(enumerate_states(lim,int(sys.argv[2])),1):
        for (h,t),mask in states.items():
            a,b,d,e = value(h,0,lim),value(t,0,lim),value(h,1,lim),value(t,1,lim)
            c=value(h,2,lim)
            if a>0 and d==b and 2<=b<=lim and all(b%j for j in range(2,int(b**.5)+1)):
                print('MIDDLE',i,a,b,h,t)
            if mask&1 and h[0]<=1 and c==e and 2<=c<=lim and all(c%j for j in range(2,int(c**.5)+1)):
                print('ROOT',i,c,h,t)
