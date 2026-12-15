"""Check the sufficient divisor conditions for primes through a million.

Count arithmetic certificates, without constructing the potentially long words.
The two seeds have the same D_H(P)=2s+1 and opposite length parities.
"""
from math import isqrt
from unified import parameters

limit = 10**6
prime = bytearray(b'\1')*(limit+1)
prime[:2] = b'\0\0'
for i in range(2,isqrt(limit)+1):
    if prime[i]:
        prime[i*i::i] = bytes((limit-i*i)//i+1)


def factors(k):
    # For a successful pair A((ell+1)/2) < p, so ell < 2 sqrt(limit).
    result = {}
    for q in range(5,2*isqrt(limit)+1,2):
        if not prime[q] or q == 7:
            continue
        for p in range(pow(k,-1,q),limit+1,q):
            if prime[p]:
                result.setdefault(p,[]).append(q)
    return result


hs, ells = factors(2), factors(4)
total = hits1 = hits3 = both = 0
print('limit','primes','class1','class3','both','union',sep='\t')
for p in range(2,limit+1):
    if prime[p]:
        total += 1
        classes = set()
        for h in hs.get(p,[]):
            for ell in ells.get(p,[]):
                if ell <= 2*h or (h-ell)%4:
                    continue
                d, d0 = (ell+1)//2, (h+1)//2
                s, rem = divmod(p-((d+1)**2-2),ell)
                assert rem == 0 and s%2 == d%2
                dq = (d0+1)**2-2+h*(d-d0)
                c, rem = divmod(p-2*dq-h*(2*s+1),2*h)
                assert rem == 0
                if s < (7 if d%2 else 2) or c < 2:
                    continue
                if h%4 == 3:
                    assert parameters(p,h,ell) == (2,d0,d,s,2*s+1,dq,c)
                assert 2*h*(2*(d+s+c)+8) == 2*p+h*h+10*h-1
                classes.add(h%4)
        hits1 += 1 in classes
        hits3 += 3 in classes
        both += len(classes)==2
    if p in (1000,10000,100000,limit):
        print(p,total,hits1,hits3,both,hits1+hits3-both,sep='\t')
