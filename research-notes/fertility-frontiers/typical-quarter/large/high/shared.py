"""Compare primitive shared-prime lift sums exactly in the cyclotomic ring."""
from itertools import product


def reduce_coeffs(c):
    return tuple(a-c[-1] for a in c[:-1])


def check(h,D,A,B):
    L = len(D)
    ia,ib = pow(A,-1,h),pow(B,-1,h)
    mean = [0]*h
    for k in range(h):
        direct,short = [0]*h,[0]*h
        for y in range(1,h):
            x = ((k+A*y)*ib)%h
            if x:
                for d,f in product(D,repeat=2):
                    direct[(y*f-x*d)%h]+=1
        for d in D:
            if (A*ib*d)%h in D:
                short[(-k*ib*d)%h]+=h
            short[(-k*ia*d)%h]-=L
            short[(-k*ib*d)%h]-=L
        if k==0:
            short[0]+=L*L
        assert reduce_coeffs(direct)==reduce_coeffs(short)
        mean = [a+b for a,b in zip(mean,direct)]
    assert reduce_coeffs(mean)==(L*L,)+(0,)*(h-2)


if not __debug__:
    raise SystemExit("Enable assertions")
total = 0
for p in (3,5,7,11,13,17,23):
    for labels in ({1},{1,p-1},{d for d in range(1,p) if d%3!=0}):
        for a,b in product(range(1,min(p,6)),repeat=2):
            check(p,labels,a,b)
            total += p
print('primitive shared-prime contractions',total)
