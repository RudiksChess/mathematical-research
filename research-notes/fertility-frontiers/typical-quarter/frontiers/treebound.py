"""Exact certificate for tree.md, adapting the catalogue from ../large/upper.py. Run with Python 3.9 or later."""

from itertools import accumulate
from functools import lru_cache
from fractions import Fraction
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions")


def catalogue(B=512):
    W, Z = 4, 64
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
    def save(v, g, b, h0, b0):
        h = v[0]
        if h > B:
            return
        assert 32 * h >= h0 and b0 >= b
        totals[g, h, b, h0, b0] += 1
        if h <= B // 2:
            length = 2 + 2 * ((B // h).bit_length() - 1)
            assert len(v) >= length
            records[h].append((v[:length], g, b))

    # v holds the child product, g and b the bin and balance sums.
    def build(v, g, d, b, first, last):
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
                    w,
                )
                if not tight and (n != 2 or d):
                    save(
                        shift(correct(f)),
                        max(5 * W // 2, min(Z * W, (m + 7 * W) // 4)),
                        min(0, w),
                        m * (m + W) * h,
                        w,
                    )
        for i in range(first, last):
            a, p, r = cells[i]
            if h * a[0] > B // 2:
                break
            t = mul(v, a)
            if t[1] - ((d + 1) // 2) * t[0] <= B:
                build(t, g + p, d + 1, b + r, i, last)

    build(unit, 0, 0, 0, 0, 0)
    for h in range(2, B // 2 + 1):
        for v, g, b in records[h]:
            cells.append((v, g, b))
            build(v, g, 1, b, 0, len(cells))
    return list(totals.items())


S = 10**16
D, N, V = 34, 280, 256
lam = Fraction(37,50)
from pathlib import Path
X = [int(x)*(S//10**9) for x in Path(__file__).with_name('treevector.txt').read_text().split()]
assert len(X)==V+1 and sum(X)<4*S and min(X)>=0 and not any(X[:10])


def up(a,b=S):
    return (a+b-1)//b


@lru_cache(None)
def power(m32, tilt=0, exponent=11):
    """Floor of S * lambda^tilt * (m32/32)^(-exponent/5)."""
    q = S * lam**tilt
    val = q.numerator**5 * 32**exponent // (q.denominator**5 * m32**exponent)
    a = 1 << ((val.bit_length()+4)//5)
    while a**5>val:
        a = (4*a + val//a**4)//5
    assert a**5<=val<(a+1)**5
    return a


def corrections():
    cat=catalogue()
    print("finite codes",sum(r for _,r in cat))
    base, rebate, p2 = ([0]*(V+1) for _ in range(3))
    for (v,h,b,h32,b0),r in cat:
        weight=power(32*h,-b)+1
        base[v]+=weight*r
        rebate[v]+=(power(h32,-b0)-weight)*r
        if h<32:
            p2[v]+=up(weight*weight)*r
    print("min initial slack",min(X[i]-base[i] for i in range(10,V+1)))
    assert all(a<=x for a,x in zip(base,X))
    return rebate,p2


# Nonnegative integer polynomial convolution. No carry since each coefficient
# is bounded by the product of the coefficient sums.
def convolve(a,b):
    assert sum(a)*sum(b)<2**128 and min(a)>=0 and min(b)>=0
    def pack(v):
        return int.from_bytes(b''.join(x.to_bytes(16,'little') for x in v),'little')
    raw=(pack(a)*pack(b)).to_bytes(16*(len(a)+len(b)-1),'little')
    return [int.from_bytes(raw[i:i+16],'little') for i in range(0,len(raw),16)]


def multisets(p2):
    M=[[S]]
    c=power(32*2,-1)+1
    assert 10*c<3*S
    p=[[],X]
    small=p2
    rem=X
    z=power(32*32,-1)+1
    for k in range(2,D):
        rem=[up(z*x) for x in rem]
        a=[0]*(k*V+1)
        a[::k]=[x+y for x,y in zip(small,rem)]
        p.append(a)
        small=[up((power(32*(2 if i==10 else max(3,(i+1)//2-3)),-1)+1)*x) for i,x in enumerate(small)]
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
                y[min(V,max(10,(r+28)//4))] += val*(power(r*(r+4))+1)
        q=C*Fraction(1001,1000)*Fraction(5,6)
        factor=up(S*q.numerator,q.denominator)
        y[V]+=sum(w*factor*(power(8*(s+4*(N-1)),0,6)+1) for s,w in enumerate(a))
    md=Fraction(1)
    for d in range(D):
        md*=Fraction(40+3*d,10*(d+1))
    assert 2*(40+3*D)<10*(D+1)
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
    assert all(X[i]+rebate[i]>y[i] for i in range(10,V+1))
