"""Exact checks for shallow.md. Python 3.9+, no dependencies."""
from fractions import Fraction as Q
from itertools import accumulate
from math import comb


def lift(p, s, d):
    return [j for x in p for j in (*range(2,x+s+1),x+s+1+d)]


def moments(p):
    r = len(p)
    m = Q(sum(p),r)
    h = [x-m for x in p]
    return m, sum(x*x for x in h)/(2*r), sum(x**3 for x in h)/(6*r), sum(x**4 for x in h)/(24*r)


def cut(p):
    return [sum(comb(i+j-1,j) for i in p) for j in range(4)]


def invariant(h):
    a,d,e=h[:3]
    return 2*a*e-d*(d+a)


def variance_at(p, j, a):
    c = len(p)
    _,k,t,_ = moments(p)
    m = Q(a,c)
    return c*c*((m**4-m*m)/12 + m*m*(k+j)+2*m*t-(k+j)**2)


def cubic(n,j):
    """Generalized rising binomial for arbitrary rational n."""
    h=Q(1)
    for i in range(j):
        h *= Q(n+i,i+1)
    return h


def symbolic_parent(p,s,d):
    f=[sum(cubic(x+s,j) for x in p) for j in range(5)]
    return [sum(f[1:i+2])+d*sum((i-j)*f[j] for j in range(i)) for i in range(4)]


def check_reduction():
    letters=[(0,0),(1,1),(2,0),(2,1)]
    starts=[[0]]+[lift([0],k,d) for k in range(2,9) for d in range(1+int(k>=3))]
    starts+=[lift(p,s,d) for p in starts[1:] for s,d in letters]
    checked=0
    for p in starts:
        r=len(p)
        m,k,t,w=moments(p)
        for d in (0,1):
            h=k+d
            b0,D0,E0,G0=symbolic_parent(p,-m,d)
            assert b0==0 and D0==r*h and E0==r*(2*h+t)
            assert G0==r*(35*h/12+5*t/2+w+d*(Q(1,12)+k))
            for i in (0,1):
                C=r*r*((2*i-Q(1,6))*h*h-t*t+2*h*(w+d*(Q(1,12)+k)))
                assert C==2*D0*G0-D0*E0-E0*E0+2*i*D0*D0
                for s in (3,5):
                    f=lift(p,s,d)
                    b,D,E,G=cut(f)
                    assert [b,D,E,G]==symbolic_parent(p,s,d)
                    q=lift(f,2,i)
                    a=len(q)
                    N=invariant(cut(q))
                    assert N==variance_at(f,i,a)
                    assert (N-(2*D*G-D*E-E*E+2*i*D*D))%b==0
                    other=lift(lift([0],3,1),2,0)
                    c=len(other)
                    gap0=variance_at(other,1-i,D0)-C
                    gap=variance_at(other,1-i,a)-N
                    assert (24*r)**12*(12*c*c)*(gap0-gap)%b==0
                    checked+=1
    print('Formal extrapolations, lift congruences and quartics',checked)


def census(limit=8192):
    # As each step at least doubles the mass, this truncation always
    # retains the first three coefficients of the current unlifted jet.
    keys={}
    counts=[0,0,0]
    matches=[]
    def visit(f,path):
        h,v=f[:2]
        key=h,invariant(f)
        if len(path)==2:
            assert keys[key]==(path,v%h)
        if len(path)>=3:
            counts[min(len(path),5)-3]+=1
            if key in keys:
                matches.append((key,keys[key],path,v%h))
        if v>limit:
            return
        for s in range((limit-v)//h+1):
            if s:
                f=tuple(accumulate(f))
            a=v+h*s
            n=2+(limit//a).bit_length()
            assert len(f)>=n+1
            g=list(accumulate(f[1:n+1]))
            if s!=1:
                visit(g,path+((s,0),))
            if s:
                for i,c in enumerate(accumulate(accumulate(f[:n-1])),1):
                    g[i]+=c
                visit(g,path+((s,1),))
    def launch():
        for k in range(2,limit+1):
            for d in range(1+int(k>=3)):
                n=2+(limit//k).bit_length()
                f=[comb(k+j-1,j) for j in range(n+1)]
                g=tuple(sum(f[1:i+2])+d*sum((i-j)*f[j] for j in range(i))
                        for i in range(n))
                yield g,((k,d),)
    # First insert every shallow key, before visiting any deeper path.
    for f,path in launch():
        h,v=f[:2]
        for s in range((limit-v)//h+1):
            if s:
                f=tuple(accumulate(f))
            for d in (0,1):
                if s>=d and (s!=1 or d):
                    g=tuple(sum(f[1:i+2])+d*sum((i-j)*f[j] for j in range(i))
                            for i in range(3))
                    key=g[0],invariant(g)
                    assert key not in keys
                    keys[key]=(path+((s,d),),g[1]%g[0])
    for f,path in launch():
        visit(f,path)
    print('Depth two histories through',limit,len(keys))
    print('Depth three, four, and five or more',*counts)
    print('Matches on (H,N)',len(matches))
    for row in matches[:4]:
        print('Sample',row)
    print('Matches on normalized triples',sum(u==w for _,(_,u),_,w in matches))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    check_reduction()
    census()
