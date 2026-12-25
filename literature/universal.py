"""Construct prescribed simultaneous cut residues. Python 3.9+, standard library.

A Plan is a compressed word. Call materialize only for feasible N.
For a fixed target H,T, build a starter for each residue class of N
with build(m, H, T, N); if N is too small it returns a larger N in that class.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import comb, lcm
from random import Random


def period(m, k):
    n, p, left = m, 2, m
    while p <= left:
        if p*p > left:
            p = left
        if left % p == 0:
            power = p
            while power <= k:
                n *= p
                power *= p
            while left % p == 0:
                left //= p
        p += 1
    return n


def add(a,b,m):
    assert len(a)==len(b)
    return tuple((x+y)%m for x,y in zip(a,b))


def sub(a,b,m):
    return add(a,tuple(-x for x in b),m)


def mul(a,b,m):
    assert len(a)==len(b)
    return tuple(sum(a[j]*b[i-j] for j in range(i+1))%m for i in range(len(a)))


def inv(a,m):
    b = [pow(a[0],-1,m)]
    for i in range(1,len(a)):
        b.append(-b[0]*sum(a[j]*b[i-j] for j in range(1,i+1))%m)
    return tuple(b)


def lift(a,m):
    total=0
    b=[]
    for x in a[1:]:
        total=(total+x)%m
        b.append(total)
    return tuple(b)


def unlift(a,h,m):
    return (h%m,)+sub(a,(0,)+a[:-1],m)


def zpower(n,k,m):
    v=1
    coeff=[1]
    for i in range(1,k+1):
        v=v*(n+i-1)//i
        coeff.append(v%m)
    return tuple(coeff)


def complete_series(h,t,s,m):
    # hare uses one more coefficient; K0 = 1 + u^2 z.
    k=len(t)-1
    assert len(h)==k+2
    kh=(1,0)+(1,)*k
    return (mul(mul(zpower(s+2,k,m),kh[:k+1],m),lift(h,m),m),
            mul(zpower(s+4,k,m),t,m))


@dataclass(frozen=True,eq=False)
class Plan:
    tag: str
    weight: int
    doubles: int
    parts: tuple = ()

    @property
    def singles(self):
        return self.weight-1-2*self.doubles

    def join(self,b):
        return Plan('join',self.weight+b.weight,self.doubles+b.doubles,(self,b))

    def lifted(self):
        return Plan('lift',self.weight+1,self.doubles,(self,))

    def completed(self):
        assert self.singles>0 and self.singles%2
        n=self.singles+self.doubles+2
        return Plan('complete',2*n+1,n,(self,))

    def materialize(self,limit=200000):
        if self.weight-1>limit:
            raise ValueError(f"Compressed witness has {self.weight-1} positions")
        def emit(w,lo):
            if w.tag=='seed':
                yield from (lo,lo+1,lo+1)
            elif w.tag=='tight':
                b=w.doubles
                a=(w.weight-3*b)//2
                leaves=a+b
                for i in range(leaves-1,-1,-1):
                    yield lo+i
                    if i<b:
                        yield lo+i
                    if i<leaves-1:
                        yield lo+2*leaves-2-i
            elif w.tag=='lift':
                yield from emit(w.parts[0],lo)
                yield lo+w.weight-2-w.doubles
            elif w.tag=='join':
                x,y=w.parts
                yield from emit(x,lo+y.weight-1-y.doubles)
                yield from emit(y,lo)
                yield lo+w.weight-2-w.doubles
            elif w.tag=='complete':
                u=w.parts[0]
                v=list(emit(u,lo))
                singles=sorted(x for x,c in Counter(v).items() if c==1)
                a=(len(singles)+1)//2
                x=max(v)+1
                yield x
                yield from v
                yield x
                for i in range(a-1,-1,-1):
                    yield singles[i]
                    if i<a-1:
                        yield singles[2*a-2-i]
                yield x+1
                yield x+1
            else:
                raise ValueError(w.tag)
        result=tuple(emit(self,1))
        freq=Counter(result)
        assert len(result)==self.weight-1 and set(freq)==set(range(1,len(freq)+1))
        assert max(freq.values())<=2 and sum(v==2 for v in freq.values())==self.doubles
        return result


def tight(n,b=None):
    if b is None:
        b=n%2
    assert n>=2 and 0<=b<=n//3 and (n-3*b)%2==0
    return Plan('tight',n,b)


def seed():
    return Plan('seed',4,1)


def direct(word,k):
    """Independent inverse recurrence enumerating every split of each interval."""
    def jets(hare):
        @lru_cache(None)
        def f(i,j):
            if i==j:
                return 1
            v=word[j-1]
            if max(word[i:j])>v:
                return 0
            return sum(f(i,b)*f(b,j-1) for b in range(i,j)
                       if v not in (word[i:b] if hare else word[b:j-1]))
        @lru_cache(None)
        def cuts(i,r):
            if not r:
                return f(i,len(word))
            return sum(f(i,j)*cuts(j,r-1) for j in range(i,len(word)+1))
        return tuple(cuts(0,j) for j in range(k+1))
    return jets(True),jets(False)


def read_plan(plan,k,m):
    """Evaluate each primitive operation independently of synthesis."""
    values={}
    stack=[(plan,k)]
    while stack:
        w,K=stack[-1]
        if (w,K) in values:
            stack.pop()
            continue
        deps=[(p,K+int(w.tag in ('complete','lift'))) for p in w.parts]
        missing=[key for key in deps if key not in values]
        if missing:
            stack.extend(missing)
            continue
        parts=[values[key] for key in deps]
        if w.tag=='tight':
            result=(zpower(w.weight,K,m),)*2
        elif w.tag=='seed':
            result=tuple(tuple(x%m for x in row) for row in direct((1,2,2),K))
        elif w.tag=='lift':
            result=tuple(lift(row,m) for row in parts[0])
        elif w.tag=='join':
            result=tuple(mul(a,b,m) for a,b in zip(*parts))
        elif w.tag=='complete':
            h,t=parts[0]
            result=complete_series(h,t[:-1],w.parts[0].singles,m)
        else:
            raise ValueError(w.tag)
        values[w,K]=result
        stack.pop()
    return values[plan,k]


def product_plan(words):
    assert words
    while len(words)>1:
        words=[a.join(b) for a,b in zip(words[::2],words[1::2])] + (words[-1:] if len(words)%2 else [])
    return words[0]


class Factory:
    def __init__(self,m,k):
        assert m>=2 and k>=0
        self.m=m
        self.k=k
        self.P=lcm(4,period(m,k+1))
        self.D=2*self.P

    def pad(self,e,k,D=1):
        step=lcm(D,period(self.m,k))
        return tight((e-2)%step+2)

    @lru_cache(None)
    def signed(self,j,k,D,n=None):
        # Compute -(1-u^j) with output precision k. If D is set,
        # the shifts track weight and parity as in Section 2.
        if n is None:
            n=lcm(2,period(self.m,j-1)) if j>1 else 2
            n*=j//n+1
        assert n>j and n%2==0 and (j==1 or n%period(self.m,j-1)==0)
        count=n-j
        f=self.pad(-n,k+count,D)
        for i in reversed(range(count)):
            f=f.join(self.pad(1,k+i+1,D)).lifted().join(self.pad(-2,k+i,D))
        return f

    @lru_cache(None)
    def factor(self,j,k,D=1,weight=1):
        first=self.signed(j,k,D)
        n=(first.weight+1-weight-2)%D+2
        return first.join(self.signed(1,k,D,n)).join(self.pad(1,k,D))

    def unit(self,row):
        k,m=len(row)-1,self.m
        assert row[0]==1
        a=[1]+[0]*k
        factors=[]
        for j in range(1,k+1):
            for _ in range((a[j]-row[j])%m):
                factors.append(self.factor(j,k))
                for i in range(k,j-1,-1):
                    a[i]=(a[i]-a[i-j])%m
        assert tuple(a)==row
        return product_plan(factors) if factors else self.pad(0,k)

    def diagonal(self,row):
        return self.unit(unlift(row,1,self.m)).lifted()

    def pair(self,h,t):
        m,k=self.m,len(h)-1
        assert len(t)==k+1
        f=(1,0,4%m)+(0,)*(k+1)
        w=seed().join(self.unit(f)).lifted()
        x,y=read_plan(w,k+2,m)
        r,s=x[1:],y[1:]
        x,y=x[:-1],y[:-1]
        det=sub(mul(x,s,m),mul(y,r,m),m)
        assert det[0]==m-1
        rhs=[]
        for row,head in [(h,r[0]),(t,s[0])]:
            b=unlift(row,head,m)
            rhs.append(sub(b,(0,)+b[:-1],m))
        p,q=rhs
        A=mul(inv(det,m),sub(mul(p,s,m),mul(q,r,m),m),m)
        C=mul(inv(det,m),sub(mul(x,q,m),mul(y,p,m),m),m)
        assert C[0]==1 and A[0]==0
        return w.join(self.unit((1,)+mul(A,inv(C,m),m))).lifted().join(self.unit(C)).lifted()

    def build(self,h,t,N=0):
        k,m,P,D=self.k,self.m,self.P,self.D
        assert len(h)==len(t)==k+1 and all(0<=x<m for x in h+t)
        K=((1,0)+(1,)*k)[:k+1]
        a=unlift(mul(h,inv(mul(zpower(1,k,m),K,m),m),m),1,m)
        b=mul(t,inv(zpower(3,k,m),m),m)+(0,)
        u=self.pair(a,b)
        weight=(2*N-2-u.weight)%D
        even=2*((k+3)//2)
        odd=even+1
        blocks=[]
        if weight%2==0:
            blocks.append(self.factor(even,k+1,D))
            weight-=1
        blocks.append(self.factor(odd if (N-1-u.doubles)%2 else even,k+1,D,weight))
        u=u.join(product_plan(blocks))
        assert (u.weight-2*N+2)%D==0 and u.singles%4==3
        N0=u.singles+u.doubles+2
        b=(N0-N)%P
        if N<N0+2*P:
            N=N0+2*P+(-b)%P
        n=N-N0+b
        U=u.join(tight(n,b))
        assert (U.singles+1)%P==0
        V=U.completed()
        assert V.doubles==N and V.weight==2*N+1
        return V


def build(m,h,t,N=0):
    """Return a Plan of the requested size, or a larger size in the same class."""
    return Factory(m,len(h)-1).build(tuple(h),tuple(t),N)
def check():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    import itertools
    ref=(14,8,12,6,3,2,3,1,1,4,4,5,7,7,13,14,11,11,5,2,6,8,9,9,10,10,12,13,15,15)
    assert Counter(ref)==Counter({i:2 for i in range(1,16)})
    h,t=direct(ref,5)
    assert tuple(x%25 for x in h)==(1,0,0,0,0,1) and t[0]>0
    print("15-symbol example",h,t)
    # Compare concrete word generation against independent interval recursions.
    base=[tight(n,b) for n in range(2,20) for b in range(n//3+1) if (n-b)%2==0]+[seed()]
    tests=base+[p.lifted() for p in base]+[x.join(y) for x in base[:6] for y in base[:6]]
    tests+=[p.completed() for p in tests if p.singles%2]
    for w in tests:
        q=direct(w.materialize(),5)
        assert all(row[0]>0 for row in q)
        assert q==read_plan(w,5,10**60)
    print("Small plan expansions checked through degree 5",len(tests))
    # Test the completion formula on all words on at most four labels of
    # length at most five, including inputs of zero fertility.
    total=0
    for n in range(1,6,2):
        for word in product(range(1,5),repeat=n):
            freq=Counter(word)
            if max(freq.values())>2 or max(word)!=len(freq):
                continue
            singles=sorted(x for x in freq if freq[x]==1)
            s=len(singles)
            c=tuple(singles[i-1] for i in tight(s+1).materialize())
            v=(5,)+word+(5,)+c+(6,6)
            a,b=direct(word,6)
            assert direct(v,5)==complete_series(a,b[:-1],s,10**60)
            total+=1
    print("Independent completion checks",total)
    rng=Random(122)
    for m,k,full in [(2,2,True),(3,1,True),(4,1,True),(5,1,False),(6,1,False),
                     (8,2,False),(9,1,False),(12,0,False),(25,2,False),(2,7,False)]:
        factory=Factory(m,k)
        rows=list(product(range(m),repeat=k+1)) if full else None
        cases=product(rows,repeat=2) if full else [((0,)*(k+1),(0,)*(k+1)),
            tuple(tuple(rng.randrange(m) for _ in range(k+1)) for _ in range(2))]
        mx=count=0
        for i,(h,t) in enumerate(cases):
            plan=factory.build(h,t,i)
            assert (plan.doubles-i)%factory.P==0
            assert read_plan(plan,k,m)==(h,t)
            n=plan.doubles+7*factory.P
            w=factory.build(h,t,n)
            assert w.doubles==n and read_plan(w,k,m)==(h,t)
            if m==2:
                w.materialize()
            mx=max(mx,plan.doubles)
            count+=1
        print("modulus",m,"degree",k,"pairs",count,"two sizes each, largest starter",mx,flush=True)

if __name__=="__main__":
    check()
