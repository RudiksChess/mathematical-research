"""Rational certificates for entropy.md using only Python's standard library."""
from fractions import Fraction as Q

a, m, T, rho = Q(24,25), Q(5,2), Q(3,2), Q(13,50)


def upper(x,r):
    """Upper endpoint for x**r on the 10^-10 mesh, using integer powers."""
    y=Q(x)**r.numerator
    b=r.denominator
    target=y.numerator*10**(10*b)
    lo,hi=0,10**10
    while hi**b*y.denominator<target:
        hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**b*y.denominator>=target:
            hi=mid
        else:
            lo=mid
    return Q(hi,10**10)


def certify(name,x,bound):
    if x>=Q(bound):
        raise ValueError((name,float(x),bound))
    print(name, '<',bound)


certify('largest weight',upper(2,-1-a),rho)
N=200
A=sum(upper(i,-1-a) for i in range(2,N+1))+upper(N,-a)/a
B=sum(upper(i,-1-a)*upper(Q(5,i+3),a) for i in range(2,N+1))
B+=upper(5,a)*upper(N,-2*a)/(2*a)
certify('leaf mass',A,'.685')
certify('leaf marked mass',B,'.499')
x=m+Q(3,2)
u=max(1/a,1/m+upper(m/x,a)/a)*upper(m,-a)
v=upper(5/(m+3),a)*upper(m,-1-a)+upper(5,a)*upper(x,-2*a)/(2*a)
w=upper(Q(3,2),1-a)*upper(m,-a)/a
certify('mass coefficient',u,'.442')
certify('marked unary coefficient',v,'.323')
certify('marked branching coefficient',w,'.440')
h=Q(1)
S=R=Q(0)
for d in range(1,31):
    h*=(T+rho*(d-1))/d
    S+=h*upper(d,-a)
    if d>=2:
        R+=h*upper(d,-2*a)
certify('tail ratio',(T+rho*30)/31,Q(1,3))
certify('multiset sum',(S+h/2)/T,'1.81')
certify('multiset sum marked',(R+h/2)/T,'.34')
certify('new mass',Q('.685')+Q('.442')*Q('.97')*Q('1.81')+Q('.001'),T)
certify('new marked mass',Q('.499')+Q('.97')*(Q('.323')+Q('.440')*Q('.34'))+Q('.001'),'.97')
