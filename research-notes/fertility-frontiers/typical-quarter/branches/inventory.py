"""Exact certificate for inventory.md, adapting the catalogue from ../frontiers/treebound.py. Run with Python 3.9 or later."""

from itertools import accumulate
from functools import lru_cache
from fractions import Fraction
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions")


def catalogue(B=512):
    W, Z = 4, 128
    width = 2 + 2 * (B.bit_length() - 1)
    unit = (1,) + (0,) * (width - 1)
    records = [[] for _ in range(B // 2 + 1)]
    cells = []
    totals = Counter()
    pads = {(0, 0): unit}

    def pad(n, j):
        if (n, j) not in pads:
            if j:
                pads[n, j] = correct(pad(n, j - 1))
            else:
                pads[n, j] = tuple(accumulate(pad(n - 1, 0)))
        return pads[n, j]

    def correct(a):
        return tuple(x - y + z for x, y, z in zip(a, (0,) + a, (0, 0) + a))

    def shift(a):
        return tuple(accumulate(a[1:]))

    def mul(a, b):
        return tuple(
            sum(a[j] * b[i - j] for j in range(i + 1))
            for i in range(min(len(a), len(b)))
        )

    # Here b denotes the balance cap alpha and h0 is in units of 1/32.
    def save(v, g, b, h0, b0, re):
        h = v[0]
        if h > B:
            return
        assert 32 * h >= h0 and b0 >= b
        totals[g, h, b, h0, b0, re] += 1
        if h <= B // 2:
            length = 2 + 2 * ((B // h).bit_length() - 1)
            assert len(v) >= length
            records[h].append((v[:length], g, b))

    # v holds the child product, g and b the bin and balance sums.
    def build(v, g, d, b, first, last, nonneg):
        h, D = v[:2]
        for j in range(B + 1):
            n0 = max(0, 4 * j - 2 * d)
            if D + (n0 - j) * h > B:
                if 2 * j >= d:
                    break
                continue
            for n in range(n0, (B - D) // h + j + 1):
                if n == 1 or not d + n // 2:
                    continue
                tight = 2 * j == d + n // 2
                m = g + (n - j) * W
                f = shift(mul(v, pad(n, j)))
                w = 1 - j + b
                save(
                    f,
                    min(Z * W, (m + 3 * W) // 2),
                    min(1 - int(tight), w),
                    8 * m * h,
                    w, nonneg and d<=9 and n-j<80,
                )
                if not tight and (n != 2 or d):
                    save(
                        shift(correct(f)),
                        max(3 * W, min(Z * W, (m + 7 * W) // 4)),
                        min(0, w),
                        m * (m + W) * h,
                        w, nonneg and d<=9 and n-j<80,
                    )
        for i in range(first, last):
            a, p, r = cells[i]
            if h * a[0] > B // 2:
                break
            t = mul(v, a)
            if t[1] - ((d + 1) // 2) * t[0] <= B:
                build(t, g + p, d + 1, b + r, i, last, nonneg and r>=0)

    build(unit, 0, 0, 0, 0, 0, True)
    for h in range(2, B // 2 + 1):
        for v, g, b in records[h]:
            cells.append((v, g, b))
            build(v, g, 1, b, 0, len(cells), b>=0)
    return list(totals.items())



S = 10**16
D, N, V = 38, 540, 512
lam = Fraction(18,25)
from pathlib import Path
X = [int(x)*(S//10**9) for x in Path(__file__).with_name('inventory_vector.txt').read_text().split()]
assert len(X)==V+1 and 2*sum(X)<9*S and min(X)>=0 and not any(X[:10])


def up(a,b=S):
    return (a+b-1)//b


@lru_cache(None)
def power(m32, tilt=0, exponent=24):
    """Floor of S * lambda^tilt * (m32/32)^(-exponent/11)."""
    q = S * lam**tilt
    val = q.numerator**11 * 32**exponent // (q.denominator**11 * m32**exponent)
    a = 1 << ((val.bit_length()+10)//11)
    while a**11>val:
        a = (10*a + val//a**10)//11
    assert a**11<=val<(a+1)**11
    return a


def corrections():
    cat=catalogue()
    print("finite codes",sum(r for _,r in cat))
    base, rebate, p2 = ([0]*(V+1) for _ in range(3))
    p2=Counter()
    weights=[Counter(),Counter()]
    for (v,h,b,h32,b0,re),r in cat:
        weight=power(32*h,-b)+1
        base[v]+=weight*r
        rebate[v]+=(power(h32,-b if re else -b0)-weight)*r
        if b>=0: weights[b][v,weight-1]+=r
        p2[v,weight]+=r
    print("min initial slack",min(X[i]-base[i] for i in range(10,V+1)))
    assert all(a<=x for a,x in zip(base,X))
    return [a+b for a,b in zip(rebate,extra(weights))],p2


# Nonnegative integer polynomial convolution. No carry since each coefficient
# is bounded by the product of the coefficient sums.
def convolve(a,b):
    assert sum(a)*sum(b)<2**128 and min(a)>=0 and min(b)>=0
    def pack(v):
        return int.from_bytes(b''.join(x.to_bytes(16,'little') for x in v),'little')
    raw=(pack(a)*pack(b)).to_bytes(16*(len(a)+len(b)-1),'little')
    return [int.from_bytes(raw[i:i+16],'little') for i in range(0,len(raw),16)]


def extra(weights):
    # Lower bounds for each class of known child multisets.
    def multisets_low(cap):
        p = [None]
        m = [[S]]
        for k in range(1,10):
            a = [0]*(k*V+1)
            for (v,w),cnt in weights[cap].items():
                a[k*v]+=cnt*w**k//S**(k-1)
            p.append(a)
            b=[0]*len(a)
            for t in range(1,k+1):
                b=[s+x for s,x in zip(b,convolve(m[k-t],p[t]))]
            m.append([e//(k*S) for e in b])
        return m

    zero,pos=map(multisets_low,(0,1))
    y=[0]*(V+1)
    for d in range(10):
        floor=-(d//2)
        for l in range(d+1):
            a=[v//S for v in convolve(pos[l],zero[d-l])]
            A,B=([0]*(4*(80-floor)) for _ in range(2))
            for t in range(floor,80):
                q1=q2=Fraction(0)
                for j in range(max(0,-t),(2*d+t)//3+1):
                    n=t+j
                    if n==1 or not d+n//2: continue
                    e=int(2*j<d+n//2)
                    q1+=lam**(j-1)*(1-lam**max(0,1+l-j-e))
                    if e and (n!=2 or d):
                        q2+=lam**(j-1)*(1-lam**max(0,1+l-j))
                A[4*(t-floor)]=int(S*q1)
                B[4*(t-floor)]=int(S*q2)
            for r,val in enumerate(convolve(a,A),4*floor):
                if val:
                    assert r>=8
                    y[min(V,(r+12)//2)] += val*power(8*r)
            for r,val in enumerate(convolve(a,B),4*floor):
                if val:
                    assert r>=10
                    y[min(V,max(12,(r+28)//4))] += val*power(r*(r+4))
    return [t//(S*S) for t in y]


def multisets(p2):
    M=[[S]]
    c=power(32*2,-1)+1
    assert 3*c<S
    p=[[],X]
    rem=X
    z=power(32*513,-1)+1
    for k in range(2,D):
        rem=[up(z*x) for x in rem]
        a=[0]*(k*V+1)
        a[::k]=rem
        for (i,w),n in p2.items():
            a[k*i]+=up(n*w**k,S**(k-1))
        p.append(a)
    for d in range(1,D):
        a=[0]*(V*d+1)
        for k in range(1,d+1):
            terms=convolve(M[d-k],p[k])
            assert len(terms)==len(a)
            a=[x+y for x,y in zip(a,terms)]
        M.append([up(t,d*S) for t in a])
    return M


def bound(M):
    y=[0]*(V+1)
    C=1/(lam*(1-lam))
    for d,a in enumerate(M):
        floor=-(d//2)
        A,B=([0]*(4*(N-floor)) for _ in range(2))
        for t in range(floor,N):
            q1=q2=Fraction(0)
            for j in range(max(0,-t),(2*d+t)//3+1):
                n=t+j
                if n==1 or d+n//2==0: continue
                q1+=lam**(j-1)
                if 2*j<d+n//2 and (n!=2 or d): q2+=lam**(j-1)
            A[4*(t-floor)]=up(S*q1.numerator,q1.denominator)
            B[4*(t-floor)]=up(S*q2.numerator,q2.denominator)
        for r,val in enumerate(convolve(a,A),4*floor):
            if val:
                assert r>=8
                y[min(V,(r+12)//2)] += val*(power(8*r)+1)
        for r,val in enumerate(convolve(a,B),4*floor):
            if val:
                assert r>=10
                y[min(V,max(12,(r+28)//4))] += val*(power(r*(r+4))+1)
        q=C*Fraction(1001,1000)*Fraction(11,13)
        factor=up(S*q.numerator,q.denominator)
        y[V]+=sum(w*factor*(power(8*(s+4*(N-1)),0,13)+1) for s,w in enumerate(a))
    md=Fraction(1)
    for d in range(D):
        md*=Fraction(27+2*d,6*(d+1))
    assert 2*(27+2*D)<6*(D+1)
    tail=4*C*md
    cost=up(S*tail.numerator,tail.denominator)
    print("arity tail per bin",cost)
    return [up(a,S*S)+cost for a in y]


if __name__=='__main__':
    print("scale",S)
    print("sum targets",sum(X))
    rebate,p2=corrections()
    y=bound(multisets(p2))
    print("minimum induction slack",min(X[i]+rebate[i]-y[i] for i in range(10,V+1)))
    if any(X[i]+rebate[i]<=y[i] for i in range(10,V+1)):
        print([(i,(X[i]+rebate[i]-y[i])/S) for i in range(10,V+1) if X[i]+rebate[i]<=y[i]][:12])
    assert all(X[i]+rebate[i]>y[i] for i in range(10,V+1))
