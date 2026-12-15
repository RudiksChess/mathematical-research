"""An integer-only certificate for the 9/7 path-mass estimate."""
from functools import lru_cache


GRID = 512
SCALE = 10**14


@lru_cache(None)
def upper(a):
    """Upper endpoint for (a/GRID)^(-9/7) in units of SCALE^-1."""
    lo,hi=0,SCALE
    b=a**9
    c=SCALE**7*GRID**9
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**7*b>=c:
            hi=mid
        else:
            lo=mid
    return hi


def ceildiv(a,b):
    return (a+b-1)//b


def check():
    # For m>=128, drop both shifts in the denominator and integrate.
    big=ceildiv(upper(128*GRID)*(4+7*64),1)
    print('Bound for means at least 128, in units 1e-14',big)
    p=5*GRID//2
    best,count=0,0
    while p<128*GRID:
        q=p+p//250
        # m in [p/G,q/G]. The denominator decreases as m decreases.
        # With x=(p/G)+s, w=(p/G-1)(p/G-2)/3,
        # T_i <= x^(-9/7) (2*(q/G)*x/(x^2+3x+w))^2.
        w=(p-GRID)*(p-2*GRID)
        n=10*p//GRID+30
        total=0
        for s in range(n+1):
            x=p+s*GRID
            z=3*x*(x+3*GRID)+w
            total+=(1+int(s>=2))*ceildiv(upper(x)*(6*q*x)**2,z*z)
        # Remainder <= 8 (q/G)^2 integral_{x/G}^infinity t^(-23/7) dt.
        total+=ceildiv(7*q*q*upper(x),2*GRID*x)
        best=max(best,total)
        p=q
        count+=1
    print('Grid intervals',count)
    print('Bound for smaller means, in units 1e-14',best)
    assert max(best,big)<SCALE*999//1000


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    check()
