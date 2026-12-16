"""Enclose the full prime offset inventory by dynamic programming on cut series."""
from fractions import Fraction
from itertools import accumulate
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

INF = 10**8
NONE = -10**8


def mul(A, B):
    return tuple(sum(A[i]*B[j-i] for i in range(j+1))
                 for j in range(min(len(A),len(B))))


def L(A):
    return tuple(accumulate(A[1:]))


def C(A):
    return tuple(x-y+z for x,y,z in zip(A,(0,)+A,(0,0)+A))


# Max-plus transfer from preceding letter (may be shared?) to last
# letter (available for a loss?). A pair keeps the matrix before appending.
EMPTY = (NONE,)*4


def chain(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (max(a+e,b+g),max(a+f,b+h),max(c+e,d+g),max(c+f,d+h))


def union(A,B):
    return tuple(map(max,A,B))


def start(A):
    return max(A[:2]),max(A[2:])


def census(N):
    # Upper data are maximum available balances, overall and for binary joins.
    # Constructive data are minimum defects, overall, with unique maximum,
    # after removing a unique maximum, and before closing a binary join.
    table=[{} for _ in range(N+1)]

    def add(A,bal,defect,unique=INF,prefix=INF,pair=EMPTY,open_pair=INF):
        D=A[1]
        if D>N:
            return
        levels=(N//D).bit_length()-1
        if max(bal) < -levels:
            return
        width=3+2*levels
        assert len(A)>=width and D>=2*A[0] and max(bal[:2])+defect>=0
        row=table[D].setdefault(A[:width],[EMPTY,EMPTY,INF,INF,INF,INF])
        row[0]=union(row[0],bal)
        row[1]=union(row[1],pair)
        for i,value in enumerate((defect,unique,prefix,open_pair),2):
            row[i]=min(row[i],value)

    width=3+2*N.bit_length()
    # A singleton cannot be the right word in a shared-maximum join.
    add(tuple(range(1,width+1)),(NONE,0,NONE,0),0,0)
    add(tuple((i+1)*(i+2)//2 for i in range(width)),(0,NONE,0,NONE),0)
    seen={}
    for D in range(2,N+1):
        for A,(b,ab,e,u,h,g) in table[D].items():
            x=A[0]
            if 2*D<=N:
                reduced=max(0,e-1)
                i,j=start(b)
                first=min(0,1+i)
                last=min(0,1+j)
                donor=min(1,1+i)
                add(L(A),(NONE,first,donor,last),reduced,reduced,e)
                add(L(C(L(A))),(first,NONE,last,NONE),reduced)
            seen.setdefault(x,[]).append((A,b,ab,e,u,h,g))
            if D+x>N:
                continue
            for y in range(1,N//D+1):
                for B,c,bc,f,v,j,l in seen.get(y,()):
                    E=B[1]
                    d=x*E+y*D
                    if d-x*y>N:
                        break
                    P=mul(A,B)
                    opened=min(e+f+1,u+j,v+h)
                    closed=max(0,opened-1)
                    pair=union(chain(b,c),chain(c,b))
                    i0,i1=start(pair)
                    if d<=N:
                        add(P,(NONE,i0,NONE,i1),closed,closed,opened,pair,opened)
                    if d-x*y<=N//2:
                        add(L(C(P)),(min(0,i0),NONE,min(0,i1),NONE),closed)
                    # Reopen a binary join and place the third block on a
                    # lower alphabet. The double maximum pays for one cut.
                    if ab!=EMPTY or bc!=EMPTY:
                        # All ordered triples occur with the first two grouped.
                        i0,i1=start(union(chain(ab,c),chain(bc,b)))
                        add(C(P),(i0-1,NONE,i1-1,NONE),min(g+f,l+e))
    result={}
    for p in range(2,N+1):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):
            continue
        low={A[2]%p for A,(_,_,e,*_) in table[p].items() if e==0}-{0}
        high={A[2]%p for A,(b,*_) in table[p].items() if max(b[:2])>=0}-{0}
        assert low<=high
        result[p]=low,high
    return result


def direct(result):
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"round8"))
    from checks import words,count
    from tree import weak
    passed=0
    for n in range(1,9):
        for w in words(n):
            if count(w,True) and count(w,False):
                p=weak(w,1)
                if p in result and weak(w,2)%p:
                    assert weak(w,2)%p in result[p][1]
                    passed+=1
        count.cache_clear()
        weak.cache_clear()
    print("eligible prefixes through length 8 checked against upper sets:",passed)


def report(N):
    result=census(N)
    if "--audit" in sys.argv:
        import csv
        with Path(__file__).with_name("offsets.csv").open() as f:
            recorded={int(row["prime"]):(set(map(int,row["attained"].split())),
                                         set(map(int,row["possible"].split())))
                      for row in csv.DictReader(f)}
        assert recorded==result
        assert len(result)==97 and sum(len(a) for a,b in result.values())==2180
        assert all(a==b for a,b in result.values())
    if "--sets" in sys.argv:
        print("prime,attained,possible")
        for p,(lo,hi) in result.items():
            print(p," ".join(map(str,sorted(lo)))," ".join(map(str,sorted(hi))),sep=",")
        return
    direct(result)
    print("prime,certified offsets,candidate offsets,all units")
    for p,(lo,hi) in result.items():
        print(p,len(lo),len(hi),p-1,sep=",")
    print("dyadic cutoff,lower U,upper U,exact rows,total rows")
    for k in range(4,N.bit_length()):
        pool=[p for p in result if p<=2**k]
        sums=[sum(Fraction(len(result[p][i]),p) for p in pool) for i in (0,1)]
        exact=sum(result[p][0]==result[p][1] for p in pool)
        print(2**k,*(f"{float(x):.8f}" for x in sums),exact,len(pool),sep=",")


if __name__=="__main__":
    report(int(sys.argv[1]) if len(sys.argv)>1 else 256)
