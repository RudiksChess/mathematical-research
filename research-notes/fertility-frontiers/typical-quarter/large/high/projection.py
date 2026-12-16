"""Independent finite checks on projection.md. No asymptotic claims."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Enable assertions")


def sizes(p, x):
    D = range(len(x))
    return [len({(x[d]+i*d) % p for d in D}) for i in range(6)]


def mixed(rhs):
    a, _, b, c, d, _ = rhs
    return a**2*b**2*c**2*d


def audit(p, x):
    D = range(len(x))

    def pi(i, d):
        return (x[d]+i*d) % p

    m = sizes(p, x)
    assert len(x)**4 <= mixed(m)
    fibers = defaultdict(list)
    for d,e in product(D, repeat=2):
        a = pi(1,d)
        if a != pi(1,e):
            continue
        t = (a+d+2*e) % p
        assert (t+pi(0,d)-2*pi(2,e)) % p == 0
        assert (2*t-pi(3,d)-pi(5,e)) % p == 0
        assert (3*t-pi(4,d)-2*pi(4,e)) % p == 0
        u, v = -pi(0,d) % p, 4*pi(3,d) % p
        assert (v-2*u-6*pi(2,d)) % p == 0
        assert (u+v-3*pi(4,d)) % p == 0
        fibers[t].append((u,v))
    assert len(x)**2 <= m[1]*sum(map(len,fibers.values()))
    nsum = 0
    for G in fibers.values():
        assert len({(v-2*u) % p for u,v in G}) == len(G)
        nsum += max(len({u for u,v in G}),len({v for u,v in G}),
                    len({(u+v) % p for u,v in G}))
    assert nsum <= m[0]*m[2]+m[3]*m[5]+m[4]**2
    return any(len({(v-u) % p for u,v in G}) < len(G) for G in fibers.values())


for p in (2,3):
    x = (0,)*p
    assert p**4 > mixed(sizes(p,x))
    print("mixed inequality fails in characteristic",p,"with intercepts",x)
for p,k in ((5,5),(7,5)):
    bad = sum(audit(p,x) for x in product(range(p),repeat=k))
    print("prime",p,"graphs checked",p**k,"undilated failures",bad)
    assert (bad>0)==(p==7)

beta = Q(41,21)
eta = 2/(4-1/beta)
assert eta == Q(82,143) and eta>Q(4,7)
print("six-slope exponent",eta)
for alpha in ("0.05192","0.0298","0.00372"):
    print("conditional mass exponent for alpha",alpha,eta*Q("0.805")*Q(alpha))
