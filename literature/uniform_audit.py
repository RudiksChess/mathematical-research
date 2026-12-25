"""Independent integer checks for the uniform capacity construction."""
from collections import Counter
from functools import lru_cache
from math import comb, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled")


@lru_cache(None)
def inverse(w,m):
    if not w:
        return 1
    x = max(w)
    c = min(m,w.count(x))
    if w[-c:] != (x,)*c:
        return 0
    blocks = [[]]
    for y in w[:-c]:
        if y == x:
            blocks.append([])
        else:
            blocks[-1].append(y)
    return slots(tuple(blocks[0]),c+1,m)*prod(inverse(tuple(a),m) for a in blocks[1:])


@lru_cache(None)
def slots(w,n,m):
    if n == 1:
        return inverse(w,m)
    return sum(inverse(w[:i],m)*slots(w[i:],n-1,m) for i in range(len(w)+1))


def cut(w,m,k):
    out=[]
    for i in range(k+1):
        out.append(slots(w,i+1,m)-sum(comb(i+1,j+1)*v for j,v in enumerate(out)))
    return out


def poly_product(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            r[i+j]+=u*v
    return r


def power(k):
    return [comb(k,j) for j in range(k+1)]


def append(p,a,m):
    # Nonempty cut generating polynomial of word with a appended maxima.
    result=[0]*(len(p)+a)
    for i in range(1,a+1):
        c=min(m,i)
        piece=poly_product(power(c+1),p)[c:]
        tail=[1] if i==a else [0]+power(a-i-1)
        for j,v in enumerate(poly_product(piece,tail)):
            result[j]+=v
    return result


def tight(s):
    s=sorted(s)
    assert len(s)%2
    j=len(s)//2
    w=(s[j],)
    for k in range(1,j+1):
        w+=(s[j-k],s[j+k])
    return w


def complete(b,A,D,K):
    # Build a positive U of the prescribed shape. One designated b-run.
    base=(b-1)*A+(b-2)*D
    assert (base+K)%2==1 and K>=3*b-4
    S=tuple(range(1,A+1))
    E=tuple(range(A+1,A+D+1))
    a=A+D+1
    U=S+tuple(x for x in E for _ in range(2))+(a,)*b
    high=list(range(a+1,a+K+1))
    B=U+tuple(x for x in high for _ in range(b-1))
    shapes=[S+E]*(b-2)+[S]
    need=[1+len(block)%2 for block in shapes]
    need[0]+=K-(b-2)-sum(need)
    extras=high[:K-b+2]
    roots=high[K-b+2:]
    C=()
    for block,num in zip(shapes,need):
        r=tight(block+tuple(extras[-num:]))
        del extras[-num:]
        if C:
            assert C[-1]>max(r)
            C+=r+(roots.pop(0),)
        else:
            C=r
    assert not extras and not roots
    assert len(C)==base+K and len(C)%2 and len(C)>=3
    assert C[-1]==B[-1] and C[-1]==max(C)
    V=B+C+(max(C)+1,)*b
    assert set(Counter(V).values())=={b}
    return U,B,C,V


def run(b):
    # Verify nonempty cuts for every capacity on the separator.
    for m in range(1,b+1):
        actual=cut((1,)+(2,)*b,m,b)
        predicted=append([1],b,m)
        assert actual==predicted
        assert (actual==[x+y for x,y in zip(power(b)+[0],power(b-1)+[0,0])][:b+1]
                if m==1 else actual==[x+y for x,y in zip(prev,power(b-m)+[0]*m)])
        prev=actual
    cases=0
    for A in (1,2):
        for D in (0,1):
            K=3*b
            if ((b-1)*A+(b-2)*D+K)%2==0:
                continue
            U,B,C,V=complete(b,A,D,K)
            for m in range(1,b+1):
                p=cut(U,m,len(U)-1)
                for _ in range(K):
                    p=append(p,b-1,m)
                assert p[:4]==cut(B,m,3)
                assert cut(C,m,3)==power(len(C)-1)[:4]
                assert not any(inverse(B[i:]+C,m) for i in range(len(B)))
                expected=append([0]+poly_product(p,power(len(C)-1)),b,m)
                assert expected[:4]==cut(V,m,3)
                assert expected[0]>0
                inverse.cache_clear()
                slots.cache_clear()
                cases+=1
    print("b",b,"separator rows",b,"completed words times capacities",cases)


if __name__=="__main__":
    for b in range(2,9):
        run(b)
