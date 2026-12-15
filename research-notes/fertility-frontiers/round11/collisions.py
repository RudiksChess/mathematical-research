"""Direct checks of collisions.md. Python 3.9+, standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt


def lift(jet, shift, double):
    """Input ordinary u-coefficients H,D,E,... . One coefficient is spent."""
    powers = [1]
    for n in range(1,len(jet)):
        powers.append(powers[-1]*(shift+n-1)//n)
    v = [sum(jet[i]*powers[j-i] for i in range(j+1)) for j in range(len(jet))]
    return tuple(sum(v[1:i+2]) + double*sum((i-j)*v[j] for j in range(i))
                 for i in range(len(v)-1))


def initial(k, mode, size):
    return lift((1,)+(0,)*size,k,mode)


def adjusted(f, mode):
    b,d,e=f[:3]
    return e + mode*b-Q(d*(d+b),2*b)


def collision(f, mode, g, other, a):
    b,d=f[:2]
    c,h=g[:2]
    n=2*b*adjusted(f,mode)
    m=2*c*adjusted(g,other)
    j=(c*n-b*m)//gcd(b,c)
    return j%a==0 and (a*(c-b)//gcd(b,c)+j//a)%(2*b*c//gcd(b,c))==0


def census(Y):
    """Check pairs from initial and two-step histories by exhaustive buckets."""
    buckets=[{} for _ in range(Y+1)]
    cuts={2**i for i in range(6,Y.bit_length())}
    counts=[0,0,0,0]
    for a in range(3,Y+1):
        d=a*(a+3)//2+1
        if gcd(a,d)==1:
            buckets[a][d%a]=[None]
    for k in range(2,isqrt(2*Y)+1):
        for ep in range(int(k>=3)+1):
            jet=initial(k,ep,3)
            d=jet[1]
            assert d==k*(k+3)//2+ep
            assert adjusted(jet,0)==Q(k**3-k,24)+ep*Q(k*k-1,2*k)
            for a in range(d,Y+1,k):
                s=(a-d)//k
                u=2*(a-ep)//k
                for mode in (0,1):
                    if s<mode or (s==1 and not mode):
                        continue
                    e=jet[2]+s*d+k*(s*(s+1)//2)+a+mode*k
                    assert (24*e-k**3-(12*ep+24*mode-1)*k-6*ep*u)%a==0
                    if gcd(a,e)==1:
                        buckets[a].setdefault(e%a,[]).append((k,ep,mode))
    print('Y, forced, other initial, ordinary prefix pair, both double prefixes')
    for a,row in enumerate(buckets):
        for group in row.values():
            for x,y in combinations(group,2):
                k2,e2,m2=y
                if x is None:
                    counts[int(y!=(3,0,0))]+=1
                    assert collision((1,0,0),1,initial(k2,e2,3),m2,a)
                    continue
                k1,e1,m1=x
                assert collision(initial(k1,e1,3),m1,initial(k2,e2,3),m2,a)
                if not e1 or not e2:
                    counts[2]+=1
                    if e1:
                        k1,k2,e2,m2=k2,k1,e1,m1
                    assert 2*(k2**4+(12*e2+24*m2-1)*k2*k2-12*e2)%k1==0
                else:
                    counts[3]+=1
                    g=gcd(k1,k2)
                    x1,x2=k1//g,k2//g
                    t=2*(a-1)//(g*x1*x2)
                    r=g*x1*t
                    c1,c2=11+24*m1,11+24*m2
                    b=r**3*(g**3*x1**3+(g*c1-6*t)*x1)+8*g**3+2*r*r*(g*c2-6*t)
                    assert (2*b)%(2*a)==0
                    assert b or 8*g%(x1*x1)==0
        if a in cuts:
            assert counts[0]==sum(1 for j in range(9,a+1,3)
                                  if j!=12 and j%4!=2)
            print(a,*counts)
    special={}
    for k in range(2,13):
        for ep in range(int(k>=3)+1):
            for mode in range(2):
                special.setdefault(adjusted(initial(k,ep,3),mode),[]).append((k,ep,mode))
    assert [(a,u) for a,u in special.items() if len(u)>1]==[(21,[(7,0,1),(8,0,0)])]


def swaps():
    checked=resonant=0
    for k in range(2,18):
        for ep in range(int(k>=3)+1):
            f=initial(k,ep,8)
            for s,t in product(range(2,27),repeat=2):
                small=lift(lift(f,s,0),t,1)
                large=lift(lift(f,s,1),t,0)
                assert all(j*j>=i*h for vec in (f,small,large)
                           for i,j,h in zip(vec,vec[1:],vec[2:]))
                assert all(y-x==k*comb(t+2+i,i) for i,(x,y) in enumerate(zip(small,large)))
                b,d=small[:2]
                h=d-(t+3)*b
                assert 2*k*abs(h)<b*(b+k)
                assert adjusted(large,0)-adjusted(small,0)==Q(k*h*h,2*b*(b+k))
                resonant+=int(h==0)
                checked+=1
                for z in (1,2,4):
                    a=h+z*b*(b+k)//gcd(b,k)
                    if a<max(d,large[1]):
                        continue
                    for i,j in product((0,1),repeat=2):
                        w=z*(k//gcd(b,k))
                        assert collision(small,i,large,j,a)==(w%2==0 and w*h==2*(j*(b+k)-i*b))
    print('Swapped pairs and resonances',checked,resonant)
    f=initial(2,0,6)
    p=lift(lift(f,3,0),2,1)
    q=lift(lift(f,3,1),2,0)
    assert p[:2]==(69,345) and q[:2]==(71,355)
    assert adjusted(p,0)==adjusted(q,0)==185
    a=69*71
    for v in (p,q):
        c,d=lift(v,a//v[0]-5,0)[:2]
        assert c==a and d%c==185 and gcd(c,d)==1
    print('Swapped unit collision at',a,'with residue',185)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    census(65536)
    swaps()
