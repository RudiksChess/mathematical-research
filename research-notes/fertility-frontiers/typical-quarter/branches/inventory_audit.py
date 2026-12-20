"""Check a small catalogue by generating polynomials in z, ordered by tree height."""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate

import inventory

B = 48


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return c


def lift(a):
    # z^2 * (a(z) - a(1)) / (z-1)
    return [0, 0] + list(accumulate(a[:0:-1]))[::-1]


def families(codes, d, budget, first=0):
    if not d:
        yield []
        return
    for i in range(first, len(codes)):
        h = sum(codes[i][0])
        if h > budget:
            break
        for tail in families(codes, d-1, budget//h, i):
            yield [codes[i]] + tail


def extend(codes):
    for d in range(1+B.bit_length()):
        for children in families(codes, d, B//max(2, 2*d)):
            P = [1]
            for g, _, _ in children:
                P = times(P, g)
            H = sum(P)
            for n in range(4*B//(3*H)+1):
                q = d + n//2
                if n == 1 or not q:
                    continue
                for j in range(q//2+1):
                    a = P[:]
                    for _ in range(j):
                        a = times(a, [1, -1, 1])
                    if n >= 2*j:
                        a = [0]*(n-2*j) + a
                    else:
                        assert not any(a[:2*j-n])
                        a = a[2*j-n:]
                    m4 = sum(v for _,v,_ in children) + 4*(n-j)
                    A = 1-j + sum(c for _,_,c in children)
                    special = d<=9 and n-j<80 and all(c>=0 for _,_,c in children)
                    g = lift(a)
                    h = sum(g)
                    if h > B:
                        continue
                    v = min(512, (m4+12)//2)
                    c = min(A, int(2*j<q))
                    yield (g, v, c), (v,h,c,8*m4*H,A,special)
                    if 2*j == q or (d,n) == (0,2):
                        continue
                    g = lift(times(g[2:], [1, -1, 1]))
                    h = sum(g)
                    if h <= B:
                        v = min(512, max(12, (m4+28)//4))
                        c = min(A,0)
                        yield (g, v, c), (v,h,c,m4*(m4+4)*H,A,special)


def check():
    codes = []
    for _ in range(B.bit_length()):
        expanded = list(extend(codes))
        codes = sorted((c for c, _ in expanded), key=lambda t: sum(t[0]))
    actual = Counter(key for _, key in expanded)
    assert actual == dict(inventory.catalogue(B))
    print("polynomial catalogue through", B, "codes", len(codes))
    sigma = F(24,11)
    assert F(423,500)*(sigma-1) == F(5499,5500)
    for s,beta,gamma in [(1,1,F(2,13)),(F(47,25),1,F(50,83)),
                         (F(47,25),F(9,10),F(35,166))]:
        assert beta*(sigma-1) - gamma*(sigma-s) == 1
    print("three product thresholds checked")


if __name__ == "__main__":
    check()
