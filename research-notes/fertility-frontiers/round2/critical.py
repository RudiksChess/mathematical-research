"""Independent finite checks and floating point illustrations of the q=1 threshold.

Usage: python3 -B critical.py
The asymptotic claim is justified by the proof, not by the floating point values.
"""
from collections import Counter
from math import comb, exp, factorial, lgamma, log, prod


def exact_sandwich(n,k):
    """One maximal-free-gap path below, all weak compositions above."""
    f = 1
    lo = hi = 1
    for _ in range(n):
        g = min(f,k)
        lo *= comb(f,g)*comb(k-1,g-1)
        hi *= comb(f+k-1,k)
        f += g
    return lo,hi


def exact_count(n,k):
    counts = Counter({1:1})
    for _ in range(n):
        new = Counter()
        for f,ways in counts.items():
            for g in range(1,min(k,f)+1):
                new[f+g] += ways*comb(f,g)*comb(k-1,g-1)
        counts = new
    return sum(counts.values()),counts[max(counts)]


def log_binom(a,b):
    return lgamma(a+1)-lgamma(b+1)-lgamma(a-b+1)


def log_bounds(n,k):
    d = (k-1).bit_length()
    m = min(d,n)
    ell = n-m
    u = 1<<m
    # The first m steps double free gaps at maximum speed.
    lo = sum(log_binom(k-1,(1<<j)-1) for j in range(m))
    hi = sum(log_binom(k+(1<<j)-1,(1<<j)-1) for j in range(m))
    # The remaining steps have F_(m+j) = u+j*k. Both products telescope.
    if ell:
        lo += lgamma(u+(ell-1)*k+1)-lgamma(u-k+1)-ell*lgamma(k+1)
        hi += lgamma(u+ell*k)-lgamma(u)-ell*lgamma(k+1)
    base = lgamma(n*k+1)-n*lgamma(k+1)
    return lo-base,hi-base


def checks():
    for k in range(1,17):
        for n in range(1,17):
            lo,hi=exact_sandwich(n,k)
            actual,leading=exact_count(n,k)
            assert leading==lo and lo<=actual<=hi
            base=factorial(n*k)//factorial(k)**n
            ell=max(0,n-(k-1).bit_length())
            assert factorial(ell*k)//factorial(k)**ell <= lo
            for bound,value in zip(log_bounds(n,k),(lo,hi)):
                assert abs(bound-(log(value)-log(base))) < 1e-9


if __name__=="__main__":
    checks()
    print("path","n","d","log_k_log_n_over_n","root_lo","root_hi","limit",sep="\t")
    for path in ["subcritical","critical","supercritical"]:
        for d in (8,16,32,64,128,256,512):
            k=1<<d
            if path=="subcritical":
                n=d*d
                limit=1
            elif path=="critical":
                # n solves n/log(n)=d up to integer rounding.
                x=d*log(d)
                for _ in range(30):
                    x=d*log(x)
                n=round(x)
                limit=exp(-1)
            else:
                n=2*d
                limit=0
            a,b=log_bounds(n,k)
            data=[log(k)*log(n)/n,exp(a/(n*k)),exp(b/(n*k)),limit]
            print(path,n,d,*(f"{x:.8f}" for x in data),sep="\t")
