"""Integer certificate for the small spare catalogue and path-pressure estimate."""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate

if not __debug__:
    raise SystemExit("Enable assertions")

B = 1024
DEN = 10**15
LIMIT = 50


def mul(A, B):
    return tuple(sum(A[i]*B[j-i] for i in range(j+1))
                 for j in range(min(len(A), len(B))))


def L(A):
    return tuple(accumulate(A[1:]))


def C(A):
    return tuple(x-y+z for x,y,z in zip(A, (0,)+A, (0,0)+A))


def catalogue():
    """Enumerate every code separately, including multiplicity of identical jets."""
    width = 4 + 2*(B.bit_length()-1)
    one = (1,) + (0,)*(width-1)
    table = [[] for _ in range(B//2+1)]
    cells = []
    counts = Counter()
    weights = Counter()
    powers = {(0,0):one}

    def save(A, balance):
        h, D = A[:2]
        if h>B:
            return
        assert 2 <= h and D >= 2*h and balance <= 1
        length = 2 + 2*((B//h).bit_length()-1)
        assert len(A) >= length
        if h<=B//2:
            table[h].append((A[:length],balance))
        counts[h]+=1
        # Lower-bound the mean correction by a multiple of one eighth.
        k = (8*(D-2*h))//h
        weights[h,balance,k]+=1

    def build(A,b,d,first,last):
        h,D=A[:2]
        for j in range(B+1):
            n0=max(0,4*j-2*d)
            if D+(n0-j)*h>B:
                # The minimum can still drop while n0=0.
                if j>=d//2:
                    break
                continue
            for n in range(n0,(B-D)//h+j+1):
                if n==1 or d+n//2==0:
                    continue
                tight=(2*j==d+n//2)
                f=L(mul(A,powers[n,j]))
                assert f[0]==D+(n-j)*h
                save(f,min(1-int(tight),1-j+b))
                if not tight and not (n==2 and d==0):
                    save(L(C(f)),min(0,1-j+b))

        # Choose the rest of this multiset in increasing order after
        # designating its greatest element as the initial child.
        for i in range(first,last):
            a,v=cells[i]
            if h*a[0]>B//2:
                break
            p=mul(A,a)
            if p[1]-((d+1)//2)*p[0]<=B:
                build(p,b+v,d+1,i,last)

    # Supply padding powers lazily. n can be larger than B.
    class Cache(dict):
        def __missing__(self,key):
            n,j=key
            if j:
                z=C(self[n,j-1])
            else:
                z=tuple(accumulate(self[n-1,0]))
            self[key]=z
            return z
    powers=Cache(powers)
    build(one,0,0,0,0)
    for h in range(2,B//2+1):
        for A,b in table[h]:
            cells.append((A,b))
            build(A,b,1,0,len(cells))
    assert counts[2]==1
    print("cutoff, cumulative number of codes")
    for k in range(1,B.bit_length()):
        print(2**k,sum(counts[h] for h in range(2,2**k+1)))
    return weights


def ceildiv(x,y):
    return (x+y-1)//y


def charge(weights):
    # Each bin sums (3/4)^(-balance)/h^2 before damping.
    bins=Counter()
    for (h,b,k),m in weights.items():
        if b>=0:
            bins[k]+=ceildiv(m*DEN*4**b,h*h*3**b)
        else:
            bins[k]+=ceildiv(m*DEN*3**(-b),h*h*4**(-b))
    return bins


def up(value):
    return ceildiv(value.numerator*DEN,value.denominator)


def first_bound(bins,left):
    a=left.numerator
    b=left.denominator*8
    return sum(ceildiv(x*b*b,(b+a*k)**2) for k,x in bins.items())


def pressure(bins,left,right):
    q=(1-left)**2
    lam=Q(3,4)
    # upper bound for sums of powers of activities without q^2.
    p1=first_bound(bins,left)
    p=[0,p1]
    for i in range(2,LIMIT):
        p.append(up(Q(1,3)**i + Q(p1,DEN)*Q(4,27)**(i-1)))
    ms=[DEN]
    for n in range(1,LIMIT):
        ms.append(ceildiv(sum(p[j]*ms[n-j] for j in range(1,n+1)),n*DEN))

    powers=[up(q**j) for j in range(2*LIMIT+3)]
    tilt=[up(lam**j) for j in range(LIMIT+2)]
    tail=up(1/(1-lam*q**3))
    total=0
    for d,m in enumerate(ms):
        J=(d+1)//2
        # 1-q+q^2 <= 1
        head=sum(tilt[j]*powers[1+2*d-j] for j in range(J+1))
        rest=ceildiv(tilt[J+1]*powers[3*J+2]*tail,DEN)
        total+=m*(head+rest)
    pref=right*(1+right**2)/(2-right)/lam
    return pref*Q(total,DEN**3)+Q(1,10**6)


if __name__=="__main__":
    bins=charge(catalogue())
    print("bins",len(bins))
    bound=first_bound(bins,Q(0))
    print("undamped first moment upper bound",Q(bound,DEN))
    assert bound<4*DEN
    assert 8*3**16*10**6 < 2**LIMIT
    left=Q(0)
    right=Q(1,1024)
    summary=[]
    while left<Q(1,2):
        val=pressure(bins,left,right)
        summary.append((val,left,right))
        left,right=right,min(Q(1,2),right*Q(21,20))
    value,low,high=max(summary)
    print("intervals",len(summary))
    print("maximum upper bound rounded up to 0.001",ceildiv(1000*value.numerator,value.denominator))
    assert value<Q(99,100)
