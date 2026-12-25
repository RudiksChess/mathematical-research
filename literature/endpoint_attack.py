"""Independent falsification tests using only forward stack counts.

Use Python 3.10 or newer, with assertions enabled. The forward pass is
deliberately separate from the cut identities being tested.
"""
from collections import Counter
from functools import lru_cache
from math import comb, prod


def forward(w, cap):
    # Store consecutive equal elements as (letter, run length).
    stack, out = [], []
    for x in w:
        while stack and stack[-1][0] < x:
            y, r = stack.pop()
            out.extend([y]*r)
        if stack and stack[-1][0] == x:
            if stack[-1][1] == cap:
                out.append(x)
            else:
                stack[-1][1] += 1
        else:
            stack.append([x,1])
    for x, r in reversed(stack):
        out.extend([x]*r)
    return tuple(out)


def words(n, max_labels):
    # Every rank word once. Removing the final letter and normalizing
    # reconstructs the unique predecessor in this recursion.
    if n == 0:
        yield ()
        return
    for w in words(n-1, max_labels):
        m = max(w, default=0)
        for x in range(1,m+1):
            if w.count(x) < 3:
                yield w+(x,)
        if m < max_labels:
            for x in range(1,m+2):
                yield tuple(y+int(y>=x) for y in w)+(x,)


def canonical(w):
    rank = {x:i for i,x in enumerate(sorted(set(w)),1)}
    return tuple(rank[x] for x in w)


def pad(n):
    return tuple(comb(n,j) for j in range(n+1))


def mul(*polys):
    out = (1,)
    for f in polys:
        temp = [0]*(len(out)+len(f)-1)
        for j,x in enumerate(out):
            for k,y in enumerate(f):
                temp[j+k] += x*y
        out = tuple(temp)
    return out


def add(f,g):
    return tuple(x+y for x,y in zip(f+(0,)*len(g),g+(0,)*len(f)))[:max(len(f),len(g))]


def run(f,a,cap):
    ans = ()
    for d in range(1,a+1):
        s = min(cap,d)
        v = mul(f,pad(1+s))[s:]
        if d<a:
            v = mul(v,(0,)+pad(a-d-1))
        ans=add(ans,v)
    return ans


def lead(f):
    return next((i,x) for i,x in enumerate(f) if x)


@lru_cache(None)
def omega(k):
    for p in range(2,k+1):
        if k%p==0:
            return 1+omega(k//p)
    assert k==1
    return 0


class Audit:
    def __init__(self):
        self.records={}
        self.branches=Counter()
        self.gaps=set()
        self.events=Counter()

    def get(self,w):
        return self.records[canonical(w)]

    def check(self,w,t,m,h):
        a,at = lead(t)
        b,bm = lead(m)
        c,ch = lead(h)
        e = omega(ch)+a-c
        assert e>=0
        size=len(w)
        if c==0:
            assert 3*(h+(0,))[1]>=2*(size-1)
            self.events['positive hare']+=1
            if size>1 and 3*h[1]==2*(size-1):
                self.events['sharp proper cuts']+=1
        root=max(w)
        pairs=()
        if size==w.count(root):
            self.branches['constant']+=1
            assert t==m==h==pad(size-1)
        elif w[-1]!=root:
            self.branches['forced']+=1
            i=size-w[::-1].index(root)
            y,z=self.get(w[:i]),self.get(w[i:])
            for r,f in enumerate((t,m,h)):
                assert f==(0,)+mul(y[r],z[r])
            if at==1:
                pairs=y[3]+z[3]
        else:
            k=1
            while w[-1-k]==root:
                k+=1
            rest=w[:-k]
            if root not in rest:
                self.branches['fresh '+str(k)]+=1
                u=self.get(rest)
                for r,f in enumerate((t,m,h)):
                    assert f==run(u[r],k,r+1)
                v,l=lead(u[2])
                if v<k:
                    q=v+1
                    assert 3*h[0]>=3*comb(k+1,q)*l+2*comb(k+1,q+1)*(len(rest)-q)
                    if k==2:
                        assert 2*len(rest)<=3*h[0]-5
                elif at==1:
                    assert lead(u[0])[1]==1
                    pairs=u[3]
            else:
                self.branches['separated '+str(k)]+=1
                i=len(rest)-rest[::-1].index(root)
                y,z=self.get(rest[:i]),self.get(rest[i:])
                suffix=self.get(w[i:])
                assert t==mul(y[0],z[0],pad(k+1))
                assert h==(0,)+mul(y[2],suffix[2])
                split=(0,)+mul(y[1],suffix[1])
                if k==2:
                    cross=mul((z[1][0],), (1,) if i==1 else mul(pad(3),self.get(rest[:i-1])[1])[2:])
                    if any(cross):
                        self.events['nonzero crossing']+=1
                        if at==1:
                            self.events['nonzero crossing at unit T lead']+=1
                    assert m==add(split,cross)
                else:
                    assert m==split
                if at==1:
                    assert lead(y[0])[1]==lead(z[0])[1]==1
                    pairs=y[3]
                    if lead(z[2])[0]>=k:
                        pairs+=z[3]
                    elif k==2 and z[1][0]>0:
                        p=suffix[2][0]
                        assert p>=3 and 2*(len(rest)-i)<=3*p-5
                        pairs+=((p,lead(z[0])[0]),)
                        self.gaps.add(pairs[-1])
        if at==1:
            assert ch%prod(p for p,tau in pairs)==0
            assert sum(omega(p)+tau-1 for p,tau in pairs)<=e
            assert b>=c-2*len(pairs)
            # D_h=2*8^(2h+6) via the Dyck bound, with h=ch.
            mu=c-2*len(pairs)
            exponent=(6*ch+19)*(omega(ch)+e)
            for j,x in enumerate(m):
                if x:
                    assert j>=mu
                    assert ((x-1)>>exponent)<comb(size-1-mu,j-mu)
            # Use E=1 and D=4 to stress the reversed sandwich. The
            # displayed constants E=2h+6 and D_h=2^(6h+19) only relax
            # these inequalities, since h >= 1.
            g=omega(ch)+e
            k0=size-1-c
            r=size-1-mu
            low=max(0,k0-g)
            assert low<=size-1 and r>=0
            for i,x in enumerate(reversed(m)):
                lower=comb(low,i)
                upper=sum(comb(r,i-j)*comb(g,j)*4**j
                          for j in range(min(g,i)+1))
                assert lower<=x<=upper,(w,i,x,lower,upper,g,r)
                if g and x>comb(r+g,i):
                    self.events['too small if D=1']+=1
                    d=2
                    while sum(comb(r,i-j)*comb(g,j)*d**j
                              for j in range(min(g,i)+1))<x:
                        d+=1
                    self.events['minimum D='+str(d)]+=1
                if g and i and lower:
                    self.events['positive lower at g>0, i>0']+=1
                self.events['reversed coefficients']+=1
            self.events['coefficients at unit T lead']+=size
            self.events['unit T lead']+=1
        else:
            pairs=None
        return pairs

    def level(self,n,alph):
        fibers=[Counter() for _ in range(3)]
        count=0
        for w in words(n,alph):
            count+=1
            for i,tab in enumerate(fibers,1):
                tab[forward(w,i)]+=1
        for w in words(n,alph):
            fs=[[tab[w]]+[0]*(n-1) for tab in fibers]
            # Split only at the first cut. Suffix entries already count
            # every remaining cut via shorter forward tables.
            for i in range(1,n):
                u,v=self.get(w[:i]),self.get(w[i:])
                for r in range(3):
                    if u[r][0]:
                        for j,x in enumerate(v[r],1):
                            fs[r][j]+=u[r][0]*x
            data=tuple(map(tuple,fs))
            try:
                pairs=self.check(w,*data)
            except AssertionError:
                print("Failure",w,data)
                raise
            if n<9 and (n<7 or max(w)<=4):
                self.records[w]=data+(pairs,)
        print("n",n,"alphabet at most",alph,"words",count,flush=True)
        return count


def uniform():
    left=[3]*4
    def generate(w):
        if len(w)==12:
            yield w
        for i,count in enumerate(left):
            if count:
                left[i]-=1
                yield from generate(w+(i+1,))
                left[i]+=1
    hist=[Counter() for _ in range(3)]
    for w in generate(()):
        for c,tab in enumerate(hist,1):
            tab[forward(w,c)]+=1
    assert all(sum(tab.values())==369600 for tab in hist)
    t,m,h=hist
    sample=Counter((h[w],m[w]) for w in h if t[w]==1 and h[w]<=9)
    for x,y in sample:
        assert x in (4,6,8,9)
        assert y==0 or (x==6 and (y in (2,6,8) or y>=10)) or (x==9 and (y in (3,5) or y>=7))
    print("3-uniform, four labels, 369600 forward inputs per capacity")
    print("(H,M) at T=1,H<=9 and number of outputs",sorted(sample.items()))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    test=Audit()
    print("Rank words with at most three copies per letter")
    print("Total",sum(test.level(n,n if n<=7 else 4) for n in range(1,10)))
    print("Branches",sorted(test.branches.items()))
    print("Tests",sorted(test.events.items()))
    print("Retained pairs encountered",sorted(test.gaps))
    uniform()
