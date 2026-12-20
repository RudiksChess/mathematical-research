"""Prime hits with independent choices on large branches. Standard library only."""
from pathlib import Path
import sys
from math import gcd, prod, comb, isqrt
from functools import lru_cache

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'next'))
from diagonals import join, lift, tight, cuts

if not __debug__:
    raise SystemExit('Run with assertions')

V=((7,3,4,5,2,2,6,7,1,8,8,9),
   (8,7,8,5,5,4,4,6,9,9,10,2,2,1,3,11,12))

def option(w,on):
    a=max(w)
    assert w[-1]==a and w.count(a)==1
    return ((a,)+w+(0,a+1,a+1) if on else w+(0,0,a+1))

def seed(on):
    u=V[0 if on else 1]
    if on:
        t=option(u,True)
        t=join(t,tight(2))
    else:
        t=option(u,False)
    for r in (0,3,4):
        v=lift(join((1,2),tight(r)) if r else (1,2))
        t=join(t,option(v,on))
    return t

def shifted(x,s):
    return [sum(comb(s+i-j-1,i-j)*x[j] for j in range(i+1))
            for i in range(len(x))]

def donor(x,s):
    _,q,e,f=shifted(x,s)
    return q,q+e,q+e+f

def build():
    seeds=[seed(i) for i in (False,True)]
    x,y=[cuts(w,True,3) for w in seeds]
    assert min(cuts(w,False,0)[0] for w in seeds)>0
    h,d,e,f=x
    delta=y[3]-f
    assert x[:3]==y[:3] and delta and gcd(h,d)==1
    return seeds,x,delta

STEPS = [2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16]
SHIFT = 21598
CERT = {10407679: [2, 3, 281, 6173],
 19906577: [2, 271, 4591],
 21146863: [2, 3, 11, 373, 859],
 149770843: [2, 3, 13, 147703],
 15278472773: [2, 367, 10407679],
 91670836639: [2, 3, 15278472773],
 2566783425893: [2, 7, 91670836639],
 1358268723691044842647816178734123: [2, 3, 53, 59, 67, 21146863, 19906577, 2566783425893],
 209173383448420905767763691525054943: [2, 7, 11, 1358268723691044842647816178734123],
 212290853101042696120616603152799856495019308857: [2, 7, 11, 3527, 66733, 209173383448420905767763691525054943],
 682864750043357844167072739775865291797481516030712080929243: [2, 3, 647, 2671, 310223, 212290853101042696120616603152799856495019308857],
 62282047517242244584287961395048711230565005255185514913547361061194700874258509531389: [2,
                                                                                          11,
                                                                                          37,
                                                                                          61,
                                                                                          2861,
                                                                                          8597,
                                                                                          249317,
                                                                                          149770843,
                                                                                          682864750043357844167072739775865291797481516030712080929243]}

@lru_cache(None)
def prove(p):
    if p<10**7:
        assert p>1 and all(p%a for a in range(2,isqrt(p)+1))
        return
    # Pocklington with a factored divisor of p-1 larger than sqrt(p).
    left=p-1
    for q in CERT[p]:
        assert 1<q<p and left%q==0
        prove(q)
        while left%q==0:
            left//=q
        assert any(pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
                   for a in range(2,1000))
    assert ((p-1)//left)**2>p

def main():
    seeds,x,delta=build()
    print("seed jets",x, "fourth difference",delta)
    pool=[(s,*donor(x,s)) for s in STEPS]
    b=prod(q for s,q,d,e in pool)
    D=sum((b//q)*d for s,q,d,e in pool)
    p=D+SHIFT*b
    prove(p)
    n=len(pool)
    assert SHIFT>=3*n+2 and b**13>p**11 and b**18>p**17
    assert n==12 and gcd(D,b)==1
    print("prime",p)
    print("prefix count",b,"digits",n,"final shift",SHIFT)
    # Direct inverse recursion for every branch, both choices and switches.
    for s,q,d,e in pool:
        assert gcd(q,(b//q)*d*delta)==1 and q>1024
        for on,w in enumerate(seeds):
            u=lift(join(w,tight(s)))
            assert cuts(u,True,2)==(q,d,e+on*delta)
            for j in range(2):
                v=option(u,j)
                assert cuts(v,False,0)[0]>0
                assert cuts(v,True,2)==(q,d+3*q,e+on*delta+3*d+(6+j)*q)
    # Reconstruct the joined second coefficient by convolution.
    h,d,e=1,0,0
    for s,q,a,c in pool:
        h,d,e=h*q,h*a+d*q,h*c+d*a+e*q
    assert (h,d)==(b,D)
    initial=shifted((h,d,e),SHIFT)[2]
    choices=[0]
    for s,q,a,c in pool:
        choices+=[v+delta*(b//q) for v in choices]
    width=max(choices)-min(choices)+n*b
    assert width<p
    answers={(initial+v+j*b)%p for v in choices for j in range(n+1)}
    assert len(answers)==(n+1)*2**n and 0 not in answers
    print("branch words",4*n,"cube",len(choices),"layers",n+1,"nonzero offsets",len(answers))
    print("least offset",min(answers),"greatest offset",max(answers))
    # Negative controls. Repeating a donor loses a digit. Ignoring the
    # width modulo a different prime can merge distinct subset sums.
    weights=[delta*(b//q) for s,q,a,c in pool]
    assert len({0,weights[0],weights[0],2*weights[0]})==3
    assert len({v%101 for v in choices})<len(choices)
    print("duplicate-donor and short-modulus controls passed")

if __name__=='__main__':
    main()
