"""Direct checks of Cartesian products of choices inside a single prime row."""
from itertools import combinations_with_replacement
from math import gcd, prod
from rectangle import constants, lift, wrap, shared, binary, count, tight, Counter, prime


def core(factors):
    assert len(set(factors)) == len(factors)
    assert all(prime(x) and x%4 == 1 for x in factors)
    A = prod(factors)
    D = sum(constants(x)[0]*(A//x) for x in factors)
    assert gcd(A,D)==1
    assert all((4*D-A//x)%x==0 for x in factors)
    return A,D


def build(factors,choices,c):
    """Return the middle word and the completed double-occurrence target."""
    assert c >= 2
    w = ()
    for a,q in zip(factors,choices):
        assert q >= a and (q-a)%4 == 0
        seed = lift(wrap((1,2),(a+1)//2-3))
        v = shared(seed,(q-a)//4)
        assert (count(v,True),binary(v,True),count(v,False))==(a,constants(a)[0]+a*((q-a)//2),q)
        if not w:
            w = v
        else:
            offset = max(w)
            w = lift(tuple(x+offset for x in v)+w)
    low = list(range(1-c,0))
    if len(low)%2==0:
        low[0] = low[1]
    u = lift(w+tight(low))
    singles = sorted(x for x,k in Counter(u).items() if k==1)
    if len(singles)%2==0:
        singles = [min(u)-1]*2+singles
    x = max(u)+1
    z = (x,)+u+(x,)+tight(singles)+(x+1,x+1)
    ranks = {x:i for i,x in enumerate(sorted(set(z)),1)}
    return u,tuple(ranks[x] for x in z)


def check(factors,start):
    A,D = core(factors)
    f = start
    while not prime(D+A*f):
        f += 1
    p = D+A*f
    # Any nondecreasing sequence of primes in this range uses the same budget.
    upper = (2*(f-2)+sum(factors))//len(factors)
    qs = [q for q in range(max(factors),upper+1,4) if prime(q)]
    assert qs
    seen = set()
    lengths = []
    for choices in combinations_with_replacement(qs,len(factors)):
        c = f-(sum(choices)-sum(factors))//2
        u,z = build(factors,choices,c)
        m = prod(choices)
        assert set(Counter(z).values())=={2}
        assert (count(u,True),binary(u,True),count(u,False))==(A,p,m)
        assert (count(z,True),count(z,False))==(p,m)
        assert m not in seen
        seen.add(m)
        lengths.append(len(z))
        count.cache_clear()
    print(','.join(map(str,factors)),p,f,','.join(map(str,qs)),len(seen),min(seen),max(seen),max(lengths),sep='\t')


if __name__=='__main__':
    print('factors','H_prime','budget','prime_choices','different_T','min_T','max_T','max_length',sep='\t')
    check([5,13],24)
    check([5,13,17],38)
    check([5,13,17,29],61)
