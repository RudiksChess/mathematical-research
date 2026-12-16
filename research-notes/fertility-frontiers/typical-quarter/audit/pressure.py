"""Lower recursion for the formal weighted catalogue at B=1024.

Python 3 standard library, interval arithmetic in units of 10^-55, exact
rational arithmetic in the final quadratic test. All activity totals use
directed rounding. No numerical approximation is trusted.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate
from math import factorial

if not __debug__:
    raise SystemExit('Assertions required')

B = 1024
S = 10**55
U = Q(1,40)
Z = 1/(1-U)
C = 1-U+U*U
LAM = Q(3,4)
R = U/Z


def ceildiv(a,b):
    return -((-a)//b)


def enclose(f):
    return S*f, S*f


def multiply(x,y):
    a,b=x
    c,d=y
    return a*c//S, ceildiv(b*d,S)


def scale(x,n,d):
    a,b=x
    return a*n//d, ceildiv(b*n,d)


def lift(x,h):
    a,b=x
    return scale((a-S*h,b-S*h),R.denominator,R.numerator)


def mul(a,b):
    return tuple(sum(a[j]*b[i-j] for j in range(i+1))
                 for i in range(min(len(a),len(b))))


def correct(a):
    return tuple(x-y+z for x,y,z in zip(a,(0,)+a,(0,0)+a))


def shift(a):
    return tuple(accumulate(a[1:]))


def catalogue():
    width=2+2*(B.bit_length()-1)
    unit=(1,)+(0,)*(width-1)
    records=[[] for _ in range(B//2+1)]
    cells=[]
    totals=Counter()
    exclusion=Counter()
    count=0
    pads={(0,0):(unit,enclose(1))}

    def pad(n,j):
        if (n,j) not in pads:
            if j:
                v,g=pad(n,j-1)
                pads[n,j]=(correct(v),scale(g,C.numerator,C.denominator))
            else:
                v,g=pad(n-1,0)
                pads[n,0]=(tuple(accumulate(v)),scale(g,Z.numerator,Z.denominator))
        return pads[n,j]

    def save(v,g,b):
        h=v[0]
        if h>B:
            return
        assert 2<=h and len(v)>=2 and v[1]>=2*h and b<=1
        assert g[1]>=g[0]>=h*S
        nonlocal count
        count+=1
        # Lower bound on S / G(u)^2 by balance.
        totals[b]+=S**3//g[1]**2
        if h<=B//2:
            length=2+2*((B//h).bit_length()-1)
            assert len(v)>=length
            records[h].append((v[:length],g,b))

    def build(v,g,d,b,first,last):
        h,D=v[:2]
        for j in range(B+1):
            n0=max(0,4*j-2*d)
            if D+(n0-j)*h>B:
                if 2*j>=d:
                    break
                continue
            for n in range(n0,(B-D)//h+j+1):
                if n==1 or not d+n//2:
                    continue
                tight=2*j==d+n//2
                t,s=pad(n,j)
                q=multiply(g,s)
                f=shift(mul(v,t))
                assert f[0]==D+(n-j)*h
                new=lift(q,h)
                w=1-j+b
                # Upper bound on S (u/z)^2 / P(u)^2.
                assert q[0]>0
                num=S**3*R.numerator**2
                den=q[0]**2*R.denominator**2
                exclusion[w]+=ceildiv(num,den)
                save(f,new,min(1-int(tight),w))
                if not tight and not (n==2 and d==0):
                    t=lift(scale(new,C.numerator,C.denominator),f[0])
                    save(shift(correct(f)),t,min(0,w))

        for i in range(first,last):
            a,p,r=cells[i]
            if h*a[0]>B//2:
                break
            t=mul(v,a)
            if t[1]-((d+1)//2)*t[0]<=B:
                build(t,multiply(g,p),d+1,b+r,i,last)

    build(unit,enclose(1),0,0,0,0)
    for h in range(2,B//2+1):
        for v,g,b in records[h]:
            cells.append((v,g,b))
            build(v,g,1,b,0,len(cells))
    return count,totals,exclusion


def coefficients(lo,hi,totals,exclusion):
    # Round a lower bound on the small activity and an upper bound
    # on the small exclusions to thousandths before taking powers.
    a=sum(Q(v,S)*(hi if k>0 else lo)**(-k)
          for k,v in totals.items())
    x=Q((a*1000)//1,1000)
    if lo>0:
        b=sum(Q(v,S)*(lo if k>0 else hi)**(-k)
              for k,v in exclusion.items())
        loss=Q(-((-b*1000)//1),1000)
    else:
        # Only coefficient one is used on this interval.
        loss=0
    coeff=[-loss,Q(0),Q(0)]
    for d in range(10):
        w=Q(0)
        for j in range(11):
            start=max(0,4*j-2*d)
            if d==0:
                start=max(start,2)
            pads=Z**(-2*start)*(1-Z**(-2*(120-start)))/(1-Z**(-2))
            if start==0:
                pads-=Z**(-2)
            w+=(hi if j==0 else lo)**(j-1)*R**2*C**(-2*j)*pads
        for r in range(min(2,d)+1):
            coeff[r]+=w*x**(d-r)/(factorial(d-r)*factorial(r))
    return x,loss,[Q((v*1000)//1,1000) for v in coeff]


if __name__=='__main__':
    count,totals,exclusion=catalogue()
    print('small codes',count)
    assert count==703981
    x,b,p=coefficients(LAM,LAM,totals,exclusion)
    print('at 3/4 lower small activity and upper exclusion',x,b)
    print('lower coefficients, thousandths',*(v*1000//1 for v in p))
    assert all(i>=j for i,j in zip(p,[Q(38,100),Q(56,100),Q(29,100)]))
    a,b,c=coefficients(Q(0),Q(35,100),totals,exclusion)[-1]
    print('through 0.35 lower linear coefficient',b)
    assert b>1
    assert Q(5,7)**10 < Q(1,25)
    bounds=[]
    for k in range(35,100):
        a,b,c=coefficients(Q(k,100),Q(k+1,100),totals,exclusion)[-1]
        assert a>0 and c>0
        disc=min(b-c/25-1,0)**2-4*a*c
        assert disc<0
        bounds.append((disc,k))
    print('intervals',len(bounds),'largest clipped discriminant',max(bounds)[0])
