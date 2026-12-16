"""Direct word and projection tests. Python 3.9+ standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import prod
from pathlib import Path
import sys

from examples import examples
base = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(base/'audit'))
from balanced import count, weak, join, pad, spare
from checks import words
sys.path.insert(0, str(base/'large'))
from arithmetic import prime

if not __debug__:
    raise SystemExit('Enable assertions')


def donor(w):
    return (len(w)>1 and w[-1]>max(w[:-1]) and
            count(w[:-1],True)>0 and count(w[:-1],False)>0)


def twist(w):
    # m Y m t M M with t below all old letters.
    m = w[-1]+1
    return (m,) + tuple(i+1 for i in w) + (1,m+1,m+1)


def children(w):
    nodes = list(spare(w))
    return sorted(count(w[i:j],True) for i,j in nodes
                  if not any(a<=i and j<=b and (a,b)!=(i,j) for a,b in nodes))


def local():
    number = 0
    for length in range(1,7):
        for y in words(length):
            w = y + (max(y)+1,)
            if not donor(w):
                continue
            u,v = pad(w,3), twist(w)
            assert count(v,False)>0 and max(Counter(v).values())<=2
            assert children(v)==children(u)==[count(w,True)]
            for j in range(6):
                assert weak(v,j)==weak(u,j)+sum(weak(u,k) for k in range(j-1))
            number+=1
    print('local donor checks through length 7, coefficients 0 to 5:',number)
    weak.cache_clear()
    count.cache_clear()


def witnesses():
    assert sorted(k for k,p in examples)==[4,5]
    for (k,p),rows in examples.items():
        assert prime(p)
        directions = {}
        primes = []
        for b,s,ws in rows:
            hs = tuple(count(w,True) for w in ws)
            assert all(donor(w) and prime(h) and weak(w,1)%h for h,w in zip(hs,ws))
            assert len(set(hs))==5 and prod(hs)==b and p**4<b**5 and b<p
            primes.append(set(hs))
            assert p == b*s+sum((b//h)*weak(w,1) for w,h in zip(ws,hs))
            offsets = []
            for j in range(6):
                y = pad(reduce(join,[twist(w) if i<j else w
                                     for i,w in enumerate(ws)]),s-3*j)
                assert max(Counter(y).values())<=2
                assert children(y)==sorted(hs)
                assert count(y,False)>0 and count(y,True)==b and weak(y,1)==p
                v = y+(max(y)+1,)
                assert count(v,True)==p and weak(v,1)==p+weak(y,2)
                offsets.append(weak(y,2)%p)
            assert offsets==[(offsets[0]+j*b)%p for j in range(6)]
            directions[b]=offsets[0]
            print('p',p,'distance',k,'factors',hs,'step',b,'offsets',*offsets)
            weak.cache_clear()
            count.cache_clear()
        assert len(primes[0] & primes[1])==5-k and len(directions)==2
        projection(p,directions)


def projection(p,directions):
    # Use all first five slopes, including zero residues.
    S = {(x+i*d)%p for d,x in directions.items() for i in range(5)}
    A,B,V = defaultdict(set),defaultdict(set),defaultdict(set)
    pairs = set()
    for d,x in directions.items():
        for e,y in directions.items():
            if x!=y:
                continue
            a = ((x+3*d)%p,(x+3*e)%p)
            b = ((x+4*d)%p,(x+2*e)%p)
            t = (x+2*d+e)%p
            assert (2*a[0]+a[1]-3*t)%p==(sum(b)-2*t)%p==0
            assert (a,b) not in pairs
            pairs.add((a,b))
            A[t].add(a)
            B[t].add(b)
            assert (x+2*d)%p not in V[t]
            V[t].add((x+2*d)%p)
    m = len(S)
    assert all(len(s)<=min(m,len(A[t])*len(B[t])) for t,s in V.items())
    assert len(directions)**2<=m*len(pairs) and len(pairs)**2<=m**5
    assert len(directions)**4<=m**7


def budgets():
    for alpha in ('0.05192','0.0298','0.00372'):
        gamma = Q('0.805')*Q(alpha)
        print('label exponent',alpha,'mass',gamma,'projection',4*gamma/7)
    assert 4*Q('0.805')*Q('0.05192')/7>Q('0.02388')
    assert 4*Q('0.805')*Q('0.00372')/7>Q('0.00171')


if __name__=='__main__':
    local()
    witnesses()
    for xs in product(range(7),repeat=5):
        projection(7,dict(enumerate(xs,1)))
    print('direction graphs tested modulo 7:',7**5)
    budgets()
