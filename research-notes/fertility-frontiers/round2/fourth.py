"""Hare fourth-root witnesses. Requires cube.py and short_hare.py."""
import argparse
from collections import Counter
from math import isqrt
from cube import constants, correction, lift, seed as fallback
from short_hare import wrap, count, uniformize


def primes(hi):
    """Primes up to hi, in descending order."""
    sieve=bytearray([1])*(hi+1)
    for p in range(2,isqrt(hi)+1):
        if sieve[p]:
            sieve[p*p:hi+1:p]=bytes((hi-p*p)//p+1)
    return [p for p in range(hi,1,-1) if sieve[p]]


def digits(f,q):
    if f%q==0:
        return 0,1
    R=(q-2)//3
    for a in range(1,R+1):
        b=(f*pow(a,-1,q))%q
        if b<=R:
            return a,b
    return None


def coeff(q,a,b):
    D,E=constants(q)
    return (D+a-1)*q+(D+b-1)*q, (E+(a-1)*(q+2))*q+(E+(b-1)*(q+2))*q+(D+a-1)*(D+b-1)


def params(f,q):
    assert q>=5
    ab=digits(f,q)
    if not ab:
        return None
    a,b=ab
    Q=q*q
    D,E=coeff(q,a,b)
    def peak(v):
        return E+(v+1)*D+Q*v*(v+3)//2
    v=((f-E)//q*pow(a+b,-1,q)-1)%q
    if peak(v)<f:
        lo,hi=0,1
        while peak(v+hi*q)<f:
            lo,hi=hi,hi*2
        while hi-lo>1:
            j=(lo+hi)//2
            if peak(v+j*q)<f:
                lo=j
            else:
                hi=j
        v+=hi*q
    assert (peak(v)-f)%Q == 0
    r=(peak(v)-f)//Q
    c=max(2,(isqrt(9+8*r)-3)//2)
    if c*(c+3)//2<r:
        c+=1
    h=c*(c+3)//2-r
    B=v-c
    if B>=3*h+2:
        return q,a,b,B,h,c
    return None


def choose(f):
    root=isqrt(isqrt(f))
    for q in primes(root):
        if q<5:
            break
        p=params(f,q)
        if p:
            return p
    return None


def part(q,s):
    r=q-3*s
    w=wrap((1,)*(1+r%2),r-2-r%2)
    return lift(correction(w,s))


def seed(f):
    p=choose(f)
    if p is None:
        return fallback(f)
    q,a,b,B,h,c=p
    u,w=part(q,a),part(q,b)
    m=max(w)
    joined=lift(tuple(x+m for x in u)+w)
    result=lift(wrap(lift(correction(wrap(joined,B-3*h),h)),c))
    assert len(result)==2*q+a+b+B+h+c+3
    return result


def test():
    for q in primes(1000):
        if q>=101:
            for f in range(q):
                ab=digits(f,q)
                assert ab and (ab[0]*ab[1]-f)%q==0
    print('All residues covered for every prime 101 to 1000')
    examples=[f for f in range(1000,9000) if choose(f)][:32]+[100003,500009,1000003,10000019]
    for f in examples:
        w=seed(f)
        if f>=100000:
            print('f',f,'params',choose(f),'seed length',len(w))
        assert choose(f) and max(Counter(w).values())<=2 and count(w)==f
    for f in examples[:3]:
        u=uniformize(2,seed(f))
        assert set(Counter(u).values())=={2} and count(u)==f
    print(len(examples),'seed and three uniform checks passed')
    for q in [101,211,503]:
        for j in range(2*q):
            f=(16*q)**4+j
            p=params(f,q)
            assert p
            _,a,b,B,h,c=p
            D,E=coeff(q,a,b)
            assert E+(B+c+1)*D+q*q*(B*(B+3)//2+B*c+h)==f
    print('1630 parameter checks passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('f',type=int,nargs='?')
    parser.add_argument('-k',type=int)
    parser.add_argument('--count',action='store_true')
    args=parser.parse_args()
    if args.f is None:
        test()
    else:
        p=choose(args.f)
        w=seed(args.f)
        if args.k is not None:
            w=uniformize(args.k,w)
        print('Parameters',p)
        print('Length',len(w))
        print('Target',*w)
        if args.count:
            print('Hare count',count(w))
