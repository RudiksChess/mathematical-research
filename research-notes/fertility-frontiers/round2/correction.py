"""Floating verification of the fixed-k asymptotic corrections in correction.md.
Run python3 -B correction.py. Uses no truncation of the excess states.
"""
from collections import Counter
from math import comb, exp, log, fsum, factorial


def excess(k,n):
    hist=Counter({1:1})
    for _ in range(n):
        new=Counter()
        for f,count in hist.items():
            for g in range(1,min(k,f)+1):
                new[f+g]+=count*comb(f,g)*comb(k-1,g-1)
        hist=new
    top=max(hist)
    return {top-f:v for f,v in hist.items()}


def constant(k):
    d=(k-1).bit_length()
    start=excess(k,d)
    lam=k-1
    s=2**d/k
    x=s-1+1/k
    m=10000
    # Euler-Maclaurin tail after m reciprocal terms.
    y=x+m
    l=fsum(1/(x+i) for i in range(m))-log(y)+1/(2*y)+1/(12*y*y)
    return (s-1)*(start.get(1,0)/start[0]-lam)+(lam**2/k)*l


def observed(k,n):
    h=excess(k,n)
    lam=k-1
    A=lam*lam/k
    total=sum(h.values())
    mean=sum(r*v for r,v in h.items())/total
    pk=exp(-lam)
    tv=0
    for i in range(max(h)+1):
        tv+=abs(h.get(i,0)/total-pk)
        pk*=lam/(i+1)
    while pk>1e-20:
        i+=1
        tv+=pk
        pk*=lam/(i+1)
    phat=total/h[0]*exp(-lam)
    fit=1+(A*log(n)+constant(k)-A/2)/n
    mean_fit=lam+(A*log(n)+constant(k)-A)/n
    tv_fit=A*log(n)/n*exp(-lam)*lam**lam/factorial(lam)
    return phat, fit, abs(phat-fit)*n*n/log(n)**2,mean,mean_fit,tv/2,tv_fit


if __name__=='__main__':
    assert abs(constant(2)-(log(2)+0.5772156649015329/2)) < 1e-12
    print("k","n","observed_ratio","corrected_ratio","scaled_error","mean","mean_fit","TV","TV_leading",sep="\t")
    for k in (2,3,4,5,8):
        for n in (25,50,100,200):
            print(k,n,*(f"{x:.9g}" for x in observed(k,n)),sep="\t",flush=True)
