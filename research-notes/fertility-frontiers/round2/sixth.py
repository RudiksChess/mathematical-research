"""Check the proposed sixth-root hare bound arithmetically and on small words."""
from math import comb,isqrt
from cube import lift, correction
from fourth import part, primes, seed as fallback
from short_hare import uniformize, wrap, count
from cube import icbrt
import argparse


def tri(x):
    return x*(x+1)//2


def U(x):
    return tri(x)+x


def R(x):
    return comb(x+2,3)+2*tri(x)+2*x


def mul(A,B):
    return [sum(A[k]*B[n-k] for k in range(n+1)) for n in range(min(len(A),len(B)))]


def power(q,n):
    return [comb(q+i-1,i) if q else int(i==0) for i in range(n)]


def lift_series(A):
    return [sum(A[1:i+2]) for i in range(len(A)-1)]


def control(q,a):
    return lift_series(mul(power(q,5),[1,0,a,a,tri(a)]))


def parameters(q,f):
    if f%q==0:
        a,b=0,1
    else:
        for a in range(1,(q-2)//3+1):
            b=(f*pow(a,-1,q))%q
            if b<=(q-2)//3 and (a*b+a+b)%q:
                break
        else:
            return None
    P=mul(mul(control(q,a),control(q,b)),control(q,1))
    Q,D,E,F=P
    assert D%(q*q)==0 and E%q==0 and (f-F)%q==0
    def M(v):
        return F+(v+2)*E+(tri(v)+2*v+2)*D+R(v)*Q
    v=(((f-F)//q)*pow(E//q,-1,q)-2)%q
    if M(v)<f:
        lo,hi=0,1
        while M(v+hi*q)<f:
            lo,hi=hi,hi*2
        while hi-lo>1:
            m=(hi+lo)//2
            if M(v+m*q)<f:
                lo=m
            else:
                hi=m
        v+=hi*q
    v+=q
    assert (M(v)-f)%(q*q)==0
    w=isqrt(q*v)
    s0=(M(v)-f)//(q*q)*pow(D//(q*q),-1,q)%q
    # Try proof parameters first, then smaller controls for compact examples.
    for y in (1+isqrt(144*q*v-1),4*w,3*w,2*w,w,w//2):
        B=v-y
        if B<2:
            continue
        A=B*Q+D
        L=M(v)-f-Q*R(y)
        s=s0+q*((2*(10*L+(y+3)*v*Q-10*A*s0)+10*A*q)//(20*A*q))
        for u in (s,s-q,s+q):
            assert (A*u-L)%Q==0
            h,ell=divmod((A*u-L)//Q,y+3)
            if h<ell or B<3*h+ell+2 or u+h<=0:
                continue
            d=max(2,(isqrt(9+8*(u+h))-3)//2)
            d+=int(U(d)<u+h)
            j=U(d)-u-h
            C=y-d
            if C>=3*j+2:
                assert M(v)-Q*R(y)-(D+B*Q)*u+Q*((y+3)*h+ell)==f
                assert verify(P,B,h,ell,C,j,d)==f
                return a,b,B,h,ell,C,j,d
    return None


def verify(P,B,h,ell,C,j,d):
    A=lift_series(mul(P,mul(power(B,4),[1,0,h,h+ell])))
    A=lift_series(mul(A,mul(power(C,3),[1,0,j])))
    return lift_series(mul(A,power(d,2)))[0]


def make(q,p):
    a,b,B,h,ell,C,j,d=p
    w=part(q,a)
    for digit in (b,1):
        x=part(q,digit)
        w=lift(tuple(t+max(x) for t in w)+x)
    w=correction(wrap(w,B-3*h-ell),h-ell)
    for _ in range(ell):
        x=max(w)+1
        w=(x+2,x+1,x)+w+(x+3,)*3
    w=lift(w)
    w=lift(correction(wrap(w,C-3*j),j))
    return lift(wrap(w,d))


def choose(f):
    for q in primes(isqrt(icbrt(f))):
        if q<5:
            break
        p=parameters(q,f)
        if p:
            return q,p
    return None


def seed(f):
    if f<0:
        raise ValueError('expected f >= 0')
    choice=choose(f)
    return make(*choice) if choice else fallback(f)


def test():
    n=0
    for q in [101,211,503]:
        for r in range(q):
            p=parameters(q,(10**5*q)**6+r)
            assert p and max(p)<=q*10**11
            n+=1
    print(n,'arithmetic checks at proof scale')
    from collections import Counter
    tests=0
    for f in range(1000000,400000000,997):
        p=parameters(5,f)
        if not p or not p[4]:
            continue
        w=make(5,p)
        if len(w)>245:
            continue
        assert max(Counter(w).values())==3
        print(f,p,len(w))
        assert count(w)==f
        tests+=1
        if tests==6:
            break
    print(tests,'direct samples')

    assert tests==6
    import sys
    previous = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(4000,previous))
        target=uniformize(3,seed(1007976))
        assert len(target)==579 and set(Counter(target).values())=={3}
        assert count(target)==1007976
        print("579-letter 3-uniform target checked at 1007976")
    finally:
        sys.setrecursionlimit(previous)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('f',type=int,nargs='?')
    parser.add_argument('-k',type=int)
    parser.add_argument('--count',action='store_true')
    args=parser.parse_args()
    if args.f is None:
        test()
    else:
        if args.k is not None and args.k<3:
            parser.error('use fourth.py for k=2')
        if args.f<0:
            parser.error('the fertility must be nonnegative')
        p=choose(args.f)
        w=seed(args.f)
        if args.k is not None:
            w=uniformize(args.k,w)
        print('Parameters',p)
        print('Length',len(w))
        print('Target',*w)
        if args.count:
            print('Hare count',count(w))
