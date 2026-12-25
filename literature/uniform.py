"""Construct a uniform word for arbitrary simultaneous capacity jets.

Python 3.9+, standard library, with universal.py in the same directory.
A Witness stores a compressed sequence of joins, single lifts and a completion.
Use synthesize(rows, modulus, N). Rows are ordered by increasing capacity.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import comb, lcm
from random import Random
from universal import Factory, tight, read_plan, mul, inv, sub, lift, zpower, period


def slots(s,t):
    return comb(s+t-1,s) if t else int(s==0)


@lru_cache(None)
def terms(a,r,i):
    # For each possible source index in formula (1), collect its multiplier.
    row=Counter()
    for j in range(i+1):
        for d in range(1,r+1):
            row[j+min(a,d)]+=slots(r-d,i-j)
    top=i+min(a,r)
    assert row.pop(top)==1
    return tuple((h,v) for h,v in row.items() if v)


def apply_run(f,a,r,m):
    c=min(a,r)
    return tuple((f[i+c]+sum(v*f[h] for h,v in terms(a,r,i)))%m
                 for i in range(len(f)-c))


def solve_run(row,a,r,m):
    f=[0]*min(a,r)
    for i,x in enumerate(row):
        f.append((x-sum(v*f[h] for h,v in terms(a,r,i)))%m)
    return tuple(f)


def size(b):
    return 3*b-4


def backsolve(row,a,b,m):
    # BC contributes u z^|C|, with |C| = -1 modulo the period.
    f=solve_run(row,a,b,m)
    assert not f[0]
    v=mul(f[1:],(1,)*(len(f)-1),m)
    for _ in range(size(b)):
        v=solve_run(v,a,b-1,m)
    return v


def powers(deg,n,m):
    return tuple((-1)**j*comb(deg,j)%m for j in range(n+1))


def coefficients(rows,m):
    """Work in first-row / consecutive-difference coordinates. In these
    coordinates W has rows -1 and delta of (1-u)^a for a >= 2."""
    b=len(rows)
    k=len(rows[0])-1
    W=[(-1%m,)+(0,)*(b+k)]+[powers(a,b+k+1,m)[1:] for a in range(2,b+1)]
    A=[]
    for i in range(b):
        target=rows[0] if not i else sub(rows[i],rows[i-1],m)
        rhs=(W[i][b-1],)+target
        for j,col in enumerate(A):
            rhs=sub(rhs,mul(W[i][j:j+k+2],col,m),m)
        # W[i] has degree i, and leading coefficient +/-1.
        assert W[i][i]**2%m==1 and not any(W[i][i+1:])
        A.append(tuple(x*W[i][i]%m for x in rhs))
    assert A[-1][0]==1
    return A


def realize(factory,rows):
    """List operations after the separator, with None meaning a fresh maximum."""
    m=factory.m
    b=len(rows)
    k=len(rows[0])-1
    def delta(k):
        return [None,factory.pad(-1,k)]
    def steps(A):
        leading=A[-1]
        assert leading[0]==1
        if len(A)==1:
            return [factory.unit(leading)]
        lower=[(int(i==len(A)-2),)+mul(col,inv(leading,m),m)
               for i,col in enumerate(A[:-1])]
        return steps(lower)+delta(len(leading)-1)+[factory.unit(leading)]
    return ([factory.pad(-b-2,k+b+1)]+delta(k+b)
            +steps(coefficients(rows,m))+delta(k))


@dataclass
class Witness:
    b: int
    alphabet: int
    steps: list

    def stats(self):
        w=self.b+2+sum(1 if p is None else p.weight for p in self.steps)
        d=sum(p.doubles for p in self.steps if p is not None)
        return w,w-1-self.b-2*d,d

    def evaluate(self,m,k):
        """Forward calculation using actual pad weights and the run operator."""
        b=self.b
        _,s,d=self.stats()
        K=size(b)
        assert s+d+K+2==self.alphabet
        length=(b-1)*s+(b-2)*d+K
        precision=k+b-1+K*(b-1)
        h=precision+self.steps.count(None)
        data=[apply_run(zpower(2,h+min(a,b),m),a,b,m) for a in range(1,b+1)]
        for p in self.steps:
            if p is None:
                data=[lift(row,m) for row in data]
                h-=1
            else:
                x,y=read_plan(p,h,m)
                assert x==y
                data=[mul(row,x,m) for row in data]
        assert h==precision
        out=[]
        for a,row in enumerate(data,1):
            for _ in range(K):
                row=apply_run(row,a,b-1,m)
            v=(0,)+mul(row,zpower(length,len(row)-1,m),m)
            out.append(apply_run(v,a,b,m)[:k+1])
        return tuple(out)

    def materialize(self,limit=200000):
        b,N=self.b,self.alphabet
        if b*N>limit:
            raise ValueError(f"Compressed witness has {b*N} positions")
        # The right operand of a join takes the lowest labels.
        chunks=[]
        lo=1
        hi=N-size(b)-1
        for p in reversed(self.steps):
            if p is None:
                chunks.append([hi])
            else:
                chunks.append([v+lo-1 for v in p.materialize(limit)]+[hi])
                lo+=p.weight-1-p.doubles
            hi-=1
        assert lo+1==hi
        U=[lo]+[hi]*b
        for xs in reversed(chunks):
            U+=xs
        return finish(U,hi,b,N)


def finish(U,full,b,N):
    """Finish using overlapping tight permutations. 'full' marks the seed."""
    counts=Counter(U)
    singles=[x for x,c in counts.items() if c==1]
    doubles=[x for x,c in counts.items() if c==2 and x!=full]
    high=list(range(max(U)+1,N))
    assert len(high)==size(b)
    B=list(U)+[x for x in high for _ in range(b-1)]
    lists=[singles+doubles]*(b-2)+[singles]
    needs=[1+len(x)%2 for x in lists]
    needs[0]+=len(high)-(b-2)-sum(needs)
    roots=high[len(high)-(b-2):]
    extra=high[:len(high)-(b-2)]
    C=[]
    for i,(labels,n) in enumerate(zip(lists,needs)):
        names=sorted(labels+extra[-n:])
        del extra[-n:]
        assert len(names)%2 and (not C or C[-1]>names[-1])
        C.extend(names[j-1] for j in tight(len(names)+1).materialize(len(names)))
        if i:
            C.append(roots[i-1])
    assert C[-1]==B[-1] and len(C)>=3 and not extra
    V=tuple(B+C+[N]*b)
    assert Counter(V)==Counter({x:b for x in range(1,N+1)})
    return V


def synthesize(rows,m,N=0):
    b=len(rows)
    k=len(rows[0])-1
    assert b>=2 and k>=0 and m>=2
    assert all(len(r)==k+1 and all(0<=v<m for v in r) for r in rows)
    K=size(b)
    h=k+b-1+K*(b-1)
    P=lcm(2,period(m,h))
    f=Factory(m,h)
    target=[]
    for a,row in enumerate(rows,1):
        v=backsolve(row,a,b,m)
        target.append(v+(0,)*(h+1-len(v)))
    w=Witness(b,N,realize(f,target))
    weight,_,d=w.stats()
    S=N-K-2
    desired=((b-1)*S+K+1)%P
    gap=(S+desired+b+1-weight)%P
    even=2*(h//2+1)
    if gap%2==0:
        w.steps.append(f.factor(even,h,P))
        gap-=1
    w.steps.append(f.factor(even+(desired-d)%2,h,P,gap))
    _,s,d=w.stats()
    count=(desired-d)%P
    if S<s+d+2*P+4:
        bound=s+d+2*P+4
        S=bound+(S-bound)%P
    n=S-s-d+count
    assert n%P==count%2==0
    w.steps.append(tight(n,count))
    w.alphabet=S+K+2
    _,s,d=w.stats()
    assert ((b-1)*s+(b-2)*d+K+1)%P==0
    return w


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rng=Random(122)
    for b,m,k,all_cases in [(2,2,1,True),(3,2,0,True),(3,2,2,False),
                            (3,3,1,False),(4,2,1,False),(5,2,1,False)]:
        if all_cases:
            choices=product(product(range(m),repeat=k+1),repeat=b)
        else:
            choices=[tuple(tuple(rng.randrange(m) for _ in range(k+1))
                           for _ in range(b))]
        lengths=[]
        expanded=0
        for i,rows in enumerate(choices):
            N=10**8 if i==1 else i
            w=synthesize(rows,m,N)
            assert w.evaluate(m,k)==rows
            if i==1:
                assert w.alphabet==N
            if w.alphabet*b<200000:
                w.materialize()
                expanded+=1
            lengths.append(w.alphabet)
        print("b",b,"m",m,"order",k,"targets",len(lengths),
              "smallest tested alphabet",min(lengths),"expanded",expanded,flush=True)


if __name__=="__main__":
    check()
