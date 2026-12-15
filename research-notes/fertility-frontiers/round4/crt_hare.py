"""Finite checks of CRT_HARE.md. Requires general_hare.py."""
from collections import Counter
from math import factorial,prod
from general_hare import apply,direct,wrap


def count(q,s,b):
    Q=prod(q)
    return b*Q+sum((x*(x+3)//2+y)*(Q//x) for x,y in zip(q,s))


def parameters(f,q):
    Q=prod(q)
    s=[f*pow(Q//x,-1,x)%x for x in q]
    if any(3*y+2>x for x,y in zip(q,s)):
        return None
    b,rem=divmod(f-count(q,s,0),Q)
    assert rem==0
    if b<2:
        return None
    return s,b


def word(q,s,b):
    w=()
    for x,y in zip(q,s):
        a=2+(x-3*y)%2
        u=apply((1,)*(a-1),[x-a,y])
        if w:
            u=tuple(t+max(w) for t in u)+w
            u=u+(max(u)+1,)
        w=u
    w=wrap(w,b)
    return w+(max(w)+1,)


def progression(m):
    shifts=[i*factorial(m) for i in range(1,m+1)]
    c=[prod(y-x for y in shifts if y!=x) for x in shifts]
    modulus=2*prod(map(abs,c))
    start=10**9
    nscale=10*m*(1+modulus*start)
    f=nscale**(m+1)+123456789
    u=[-f*pow(1+b,-1,abs(d))%abs(d) for b,d in zip(shifts,c)]
    for n in range(start+1,2*start):
        x=1+modulus*n
        q=[x+b for b in shifts]
        s=[]
        for qi,ci,ui in zip(q,c,u):
            a,r=divmod(f+ui*qi,ci)
            assert r==0
            si=a%qi
            if not (qi<12*si<3*qi):
                break
            s.append(si)
        else:
            expected,b=parameters(f,q)
            assert s==expected and count(q,s,b)==f
            assert (10*m*x)**(m+1)>=f and (10*m*x)**(m+1)<=2**(m+1)*f
            print('m',m,'target digits',len(str(f)),'progression trials',n-start)
            return
    raise AssertionError('finite example search exhausted')


def test():
    for m in range(2,7):
        q=[5,7,11,13,17,19][:m]
        for j in range(4):
            s=[(i+j)%((x-2)//3+1) for i,x in enumerate(q)]
            b=j+2
            f=count(q,s,b)
            assert parameters(f,q)==(s,b)
            w=word(q,s,b)
            assert direct(w)[0]==f and max(Counter(w).values())<=2
    print('20 direct seed checks through six coprime moduli')
    for m in range(2,7):
        progression(m)


if __name__=='__main__':
    test()
