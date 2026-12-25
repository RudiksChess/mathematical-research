"""Check the exact one-double construction in truncated series."""
from itertools import product
from two_pairs import system


def check(m, n, t, h, r):
    k = len(t)-1
    xx = system(m,n)[0]
    z = (1,)*n
    one = (1,)+(0,)*(n-1)
    u = (0,)+one[:-1]
    v = (0,)+u[:-1]

    def add(a,b):
        return tuple((x+y)%m for x,y in zip(a,b))

    def sub(a,b):
        return tuple((x-y)%m for x,y in zip(a,b))

    def mul(a,*args):
        for b in args:
            a = tuple(sum(a[i]*b[j-i] for i in range(j+1)) % m for j in range(n))
        return a

    def inv(a):
        assert a[0] == 1
        c = [1]
        for j in range(1,n):
            c.append(-sum(a[i]*c[j-i] for i in range(1,j+1)) % m)
        return tuple(c)

    def lift(a):
        return mul(z,a[1:]+(0,))

    d = sub(h,t)
    if m%2 == 0:
        if r==2 and any(x%2 for x in d[1::2]):
            return False
        if r==1 and (d[0]%2 or any((x-y)%2 for x,y in zip(d[1::2],d[2::2]))):
            return False
    # If the final odd-indexed bit has no partner, fill the next coefficient.
    d += (d[-1] if r==1 and k%2 else 0,)+(0,)*(n-k-2)
    iz = inv(z)
    pad = mul(u,iz)
    if r==2:
        pad = mul(pad,pad)
    tp = add(one,mul(pad,t+(0,)*(n-k-1)))
    dp = mul(pad,d)
    g = mul(iz,iz,tp)
    f = tuple(x if j%2==0 else 0 for j,x in enumerate(g))
    o = sub(g,f)[1:]+(0,)
    p = mul(o,inv(f))
    V = mul(iz,iz,dp,inv(f))
    U = add(one,mul(v,p))
    c = sub(mul(iz,iz,U),mul(v,V))
    a = mul(u,iz,U,inv(c))
    if m%2==0:
        assert all(x%2==0 for x in c[1::2]+f[1::2])
        assert a[0]%2==0 and all((x-y)%2==0 for x,y in zip(a[1::2],a[2::2]))
    x,y = (mul(lift(mul(s,c)),f) for s in xx(a))
    for _ in range(r):
        x,y = lift(x),lift(y)
    assert (x[:k+1], y[:k+1]) == (t,h)
    return True


for m,k in [(2,0),(2,1),(2,2),(2,4),(3,1),(4,1),(6,1)]:
    for r in [1,2]:
        total = sum(check(m,k+6,p[:k+1],p[k+1:],r)
                    for p in product(range(m),repeat=2*(k+1)))
        bits = 0 if m%2 else (k+1)//2 if r==2 else k//2+1
        assert total*2**bits == m**(2*(k+1))
        print('m',m,'k',k,'length',('even' if r==1 else 'odd'),'pairs',total)
