"""Run python3 -B agreement.py in the directory containing moments.py."""
from collections import Counter
from fractions import Fraction
from math import comb, exp, factorial, prod
from moments import arrangements, forward


def direct(n,k):
    hist=Counter()
    for w in arrangements([k]*n):
        is_equal = forward(w,True)==forward(w,False)
        marked=[i for i,x in enumerate(w) if any(w[j]==x and max(w[j:i+1])==x for j in range(i))]
        assert is_equal == all(i+1==len(w) or w[i+1]>=w[i] for i in marked)
        if is_equal:
            hist[len(marked)] += 1
    return hist


def insertion(k,n):
    hist=Counter({0:1})
    for j in range(n):
        nxt=Counter()
        for t,x in hist.items():
            f=k*j+1-t
            for g in range(1,min(k,f)+1):
                nxt[t+k-g] += x*comb(f,g)*comb(k-1,g-1)
        hist=nxt
        yield hist


def formula(n,k):
    d=(k-1).bit_length()
    assert n>=d
    t=k*d+1-2**d
    a=k-1+t
    B=prod(comb(k-1,2**j-1) for j in range(1,d))
    num=B*factorial(k*n-a)
    den=factorial(2**d-k)*factorial(k)**(n-d)
    assert num%den==0
    return t,num//den


if __name__=='__main__':
    print('k','n','agreement_probability','actual_over_asymptotic','conditional_mean_excess',sep='\t')
    for k in range(2,9):
        for n,hist in enumerate(insertion(k,100),1):
            size=factorial(k*n)//factorial(k)**n
            if size<=120000:
                assert hist==direct(n,k)
            if n<(k-1).bit_length():
                continue
            t,A=formula(n,k)
            assert t==min(hist) and A==hist[t]
            n_agree=sum(hist.values())
            assert 0<n_agree<=size
            if n in [5,25,100]:
                print(k,n,'%.9g'%(n_agree/size),'%.8f'%(n_agree/A/exp(k-1)),
                      '%.8f'%(sum((m-t)*x for m,x in hist.items())/n_agree),sep='\t')
