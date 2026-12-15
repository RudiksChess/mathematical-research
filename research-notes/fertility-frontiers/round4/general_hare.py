"""Finite tests of GENERAL_HARE.md. Python 3.9+ standard library only."""
from collections import Counter
from functools import lru_cache
from math import comb


def mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]


def power(a,b):
    """Integer powers of series of constant term one."""
    assert a[0]==1
    d=len(a)-1
    if b<0:
        inv=[1]
        for j in range(1,d+1):
            inv.append(-sum(a[i]*inv[j-i] for i in range(1,j+1)))
        return power(inv,-b)
    # Binomial expansion, increasing minimum degree at each step.
    out=v=[1]+[0]*d
    for i in range(1,d+1):
        v=mul(v,[0]+a[1:])
        out=[u+comb(b,i)*w for u,w in zip(out,v)]
    return out


def zpow(b,d):
    if b<0:
        return [(-1)**i*comb(-b,i) for i in range(d+1)]
    return [1]+[comb(b+i-1,i) for i in range(1,d+1)]


@lru_cache(None)
def correction(r,d):
    a=[1]+[0]*d
    for j in range(1,r):
        t=mul([1]*(d+1),correction(r-j,d))
        for i in range(j+1,d+1):
            a[i]+=t[i-j-1]
    return a


def multiplier(p,d,sign=1):
    b,*h=p
    out=zpow(sign*b,d)
    for r,(a,c) in enumerate(zip(h,h[1:]+[0]),2):
        out=mul(out,power(correction(r,d),sign*(a-c)))
    return out


def dual(params):
    """Form the functional polynomial by extending the suffix to the left."""
    a=[1]
    for d,p in enumerate(reversed(params),1):
        u=mul(a+[0],[1]*(d+1))
        a=mul(u,multiplier(p,d))
        a[d]-=u[d]
    return a


def lift(g):
    return mul(g[1:],[1]*(len(g)-1))


def controls(q,digits):
    d=len(digits)
    g=[1]+[0]*d
    for s in digits:
        g=mul(g,lift(multiplier([q,s],d+1)))
    return g


def forward(g,params):
    for p in params:
        g=lift(mul(g,multiplier(p,len(g)-1)))
    return g[0]


def wrap(w,b):
    assert b==0 or b>=2
    for i in range(b//2):
        x=max(w)+1
        w=(x,)*(1+int(i==0 and b%2==1))+w+(x+1,)
    return w


def correct(w,r):
    x=max(w)+r
    return tuple(range(x,x-r,-1))+w+(x+1,)*r


def apply(w,p):
    b,*h=p
    for r,(a,c) in enumerate(zip(h,h[1:]+[0]),2):
        assert a>=c
        for _ in range(a-c):
            w=correct(w,r)
            b-=r+1
    w=wrap(w,b)
    return w+(max(w)+1,)


def materialize(q,digits,params):
    w=()
    for s in digits:
        b=2+(q-3*s)%2
        u=apply((1,)*(b-1),[q-b,s])
        if w:
            u=tuple(x+max(w) for x in u)+w
            u=u+(max(u)+1,)
        w=u
    for p in params:
        w=apply(w,p)
    return w


def direct(w,d=0):
    """Independent binary split recurrence on actual words and all weak cuts."""
    @lru_cache(None)
    def rec(i,j):
        if i==j:
            return 1
        if max(w[i:j])!=w[j-1]:
            return 0
        return sum(rec(i,s)*rec(s,j-1) for s in range(i,w.index(w[j-1],i,j)+1))

    @lru_cache(None)
    def cut(j,k):
        if k==0:
            return rec(0,j)
        return sum(cut(i,k-1)*rec(i,j) for i in range(j+1))

    return [cut(len(w),k) for k in range(d+1)]


def choose(q,d,r):
    if r==0:
        return [0]+[1]*(d-1)
    for a in range(1,(q-2)//3+1):
        b=pow(a,-1,q)*r%q
        if b>(q-2)//3:
            continue
        digits=[a,b]+[1]*(d-2)
        e=[1]+[0]*d
        for s in digits:
            e=mul(e,[1,s]+[0]*(d-1))
        if all(x%q for x in e):
            return digits
    raise ValueError('No digits found')


def encode(f,g,center,q):
    d=len(g)-1
    a=[1]
    rem=f-g[d]
    for j in range(1,d):
        assert rem%q**j==g[d-j]%q**j==0
        r=(rem//q**j)*pow(g[d-j]//q**j,-1,q)%q
        a.append(center[j]+(r-center[j]+q//2)%q-q//2)
        rem-=a[j]*g[d-j]
    assert rem%q**d==0
    return a+[rem//q**d]


def default(d,n):
    width=10000**(d-1)*n
    delta=width//(10*d*d)
    return [width]+[(d-j+1)*delta for j in range(2,d+1)]


def recover(a,n):
    """Reverse realization around fixed integer centers, using integer bisection."""
    d=len(a)-1
    if d==1:
        assert a[1]>=2
        return [[a[1]]]
    p=default(d,n)
    delta=p[-1]
    for i in range(d):
        radius=delta//3 if i else p[0]//1000000
        lo,hi=p[i]-radius,p[i]+radius
        def error(x):
            p[i]=x
            return mul(a,multiplier(p,d,-1))[d]
        assert error(lo)>=0>=error(hi)
        while hi-lo>1:
            mid=(lo+hi)//2
            if error(mid)>=0:
                lo=mid
            else:
                hi=mid
        p[i]=min((lo,hi),key=lambda x:abs(error(x)))
    h=p[1:]
    assert h==sorted(h,reverse=True) and h[-1]>=0 and p[0]>=2+2*h[0]+sum(h)
    u=mul(a,multiplier(p,d,-1))
    assert u[-1]==0
    old=[u[0]]+[u[i]-u[i-1] for i in range(1,d)]
    return [p]+recover(old,n)


def test():
    for r in range(1,10):
        for w in [(1,),(2,1),(1,2,1,2),(1,2,3)]:
            predicted=mul(direct(w,10),mul(zpow(r+1,10),correction(r,10)))
            assert direct(correct(w,r),10)==predicted
    print('36 correction checks through degree 10, multiplicities 1 to 9')
    for d in range(2,9):
        for r in [0,1,2]:
            q=11
            s=[r]+[1]*(d-1)
            params=[[j+3]+[1]*(j-1) for j in range(d,0,-1)]
            w=materialize(q,s,params)
            assert max(Counter(w).values())<=d
            g=controls(q,s)
            assert direct(w)[0]==forward(g,params)==mul(dual(params),g)[d]
    print('21 full seed checks against the independent binary split recurrence')
    q=503
    for d in range(2,9):
        for r in range(q):
            s=choose(q,d,r)
            g=controls(q,s)
            assert g[d]%q==r and g[0]==q**d
            assert all(g[i]%q**(d-i)==0 and g[i]%q**(d-i+1) for i in range(d))
    print('All residues modulo 503 verified in degrees 2 through 8')
    for d in range(2,7):
        n=10**(14*d)
        center=dual([default(j,n) for j in range(d,0,-1)])
        for residue in (0,37,419):
            g=controls(q,choose(q,d,residue))
            base=mul(center,g)[d]
            f=base+q*(n//7+residue)
            a=encode(f,g,center,q)
            params=recover(a,n)
            assert a==dual(params) and forward(g,params)==f
        print('Reconstructed three targets of',len(str(f)),'digits in degree',d)


if __name__=='__main__':
    test()
