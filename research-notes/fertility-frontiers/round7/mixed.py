"""Checks for mixed.md. Python >=3.9, no external dependencies."""
from collections import Counter
from functools import cache
from itertools import count, product
from math import comb, prod

HH, HT, TT, TH = 'HH', 'HT', 'TT', 'TH'


def score(word, signs, side):
    """Inverse interval cuts for one of the two transformations."""
    @cache
    def ways(i,j):
        if i==j:
            return 1
        m=word[j-1]
        if max(word[i:j]) != m:
            return 0
        lo,hi=i,j
        if signs[m][side]=='H':
            hi=word.index(m,i,j)+1
        else:
            for h in range(j-2,i-1,-1):
                if word[h]==m:
                    lo=h+1
                    break
        return sum(a*ways(h,j-1) for h in range(lo,hi) if (a:=ways(i,h)))

    @cache
    def cuts(i,j):
        if j==0:
            return ways(i,len(word))
        return sum(a*cuts(h,j-1) for h in range(i,len(word)+1) if (a:=ways(i,h)))

    return lambda j: cuts(0,j)


def data(word, signs, side):
    c=score(word,signs,side)
    v=0
    while not c(v):
        v+=1
    lam=c(v)
    assert 2*(c(v+1)-lam)>=len(word)+v+1
    return v,lam


def omega(x):
    a,p=0,2
    while p<=x:
        while x%p==0:
            a+=1
            x//=p
        p+=1
    return a


def catalan(n):
    return comb(2*n,n)//(n+1)


def exhaustive():
    seen=0
    for n in range(1,6):
        for width in range(1,n+1):
            for word in product(range(width),repeat=n):
                c=Counter(word)
                if len(c)!=width:
                    continue
                for signs in product((HH,HT,TT),repeat=width):
                    a,f=data(word,signs,0)
                    b,g=data(word,signs,1)
                    w=sum(c[x]-1 for x in c if signs[x]==HT)
                    e=omega(f)+b-a
                    d=w+b-a
                    assert min(e,d)>=0
                    if not e:
                        assert g<=catalan(2*f-2)
                    if not d:
                        assert g<=f
                    k=c[width-1]
                    if k>=2 and signs[-1]==HT and a==b==0:
                        if omega(f)<k or w-(k-1)<k:
                            assert g<=catalan(2*f-2)
                    seen+=1
    print('Exhaustive ordered word/sign checks',seen)


def join(l,r,y):
    assert l and r and max(r)<l[-1]<y and max(l)<y
    return l+r+[y]


def tight(n,fresh):
    w=[next(fresh)]*(2-n%2)
    while len(w)<n:
        w=join([next(fresh)],w,next(fresh))
    return w


def setup(factors,extra):
    """Build a target at the proved threshold plus a nonnegative offset."""
    k=len(factors)
    a=sorted(factors,key=lambda x:x!=3)
    assert min(a)>=2 and k>=2 and extra>=0
    low=count()
    x=tight(a[0]-1,low)
    bs=[tight(b-1,low) for b in a[1:]]
    if k==2:
        t=a[0]+4+extra
        r=tight(t-a[0]-3,low)
        z,u,v,m=(next(low) for _ in range(4))
        p=[z]
        singles=sorted(i for i,j in Counter(p+r+x+bs[0]).items() if j==1)
        c=[singles.pop(0)] if len(singles)%2 else [-1,-1]
        for i in range(0,len(singles),2):
            c=join([singles[i]],c,singles[i+1])
    else:
        # Temporary symbols for high letters. Resolve them after all low choices.
        w,z,q,u=-4,-3,-2,-1
        if k%2==0 and all(b==3 for b in a):
            p=[z]*(k-1)+[w]*k+[q]
            for i in range(k-2):
                bs[i]=[u if i<(k-2)//2 else q]*2
            peaks=[q,z]
        else:
            p=[z]*(k-1)
            need=k-3
            for block in bs:
                weight=block.count(block[-1])
                if weight<=need:
                    block[-weight:]=[u]*weight
                    need-=weight
            assert need==0
            peaks=[u,z]
        deficits=[[i] for i,n in Counter(x+sum(bs,[])).items() if i>=0
                  for _ in range(k-n)]
        length=k+2*len(deficits)+k*(k+1)+extra
        t=len(p)+length+2+a[0]
        j,s=divmod(k*(k+1)+extra,k+1)
        leaves=deficits
        for i in range(j):
            b=next(low)
            if i<s:
                leaves.extend([[b],[b]*(k-1)])
            else:
                leaves.append([b]*k)
        e1,e2,e3=([next(low)]*k for _ in range(3))
        r=[next(low)]*k
        levels=[]
        for leaf in leaves:
            b=next(low)
            levels.append(b)
            r=join(r,leaf,b)
        assert len(r)==length
        names={i:next(low) for i in range(-4,0)}
        p=[names[i] for i in p]
        bs=[[names.get(i,i) for i in block] for block in bs]
        u=names[u]
        v,m=next(low),next(low)
        roots=[names[i] for i in peaks]+levels[::-1]
        c=join(e3,e2,roots[-1])
        c=join(c,e1,roots[-2])
        for i in range(len(levels)-1,-1,-1):
            c=join(c,[roots[i+2]]*(k-2),roots[i])
    word=p+r+[u]+x+[u,v]
    for block in bs:
        word.extend(block+[v])
    word=tuple(word+c+[m]*k)
    assert set(Counter(word).values())=={k}
    assert sorted(set(word))[-3:]==[u,v,m]
    return word,t


def cofinite():
    seen=0
    for factors in ((2,3),(3,3),(2,2,2),(3,4,5),(3,)*4,(3,3,2,3),
                    (2,3,4,5,6),(3,)*6):
        for extra in range(len(factors)+1):
            word,t=setup(factors,extra)
            for pattern in [(HH,), (TT,), (HH,TT), (TH,HT,TT,HH)]:
                signs={a:pattern[a%len(pattern)] for a in word}
                for a in sorted(signs)[-3:]:
                    signs[a]=HT
                actual=tuple(score(word,signs,i)(0) for i in range(2))
                assert actual==(prod(factors),t), (factors,extra,actual)
                seen+=1
    print('Construction checks',seen)


def reverse(k,j):
    low=count()
    # k-1 blocks low in the alphabet, then one arbitrarily long first block.
    small=[[next(low)]*k for _ in range(k-1)]
    big=[next(low)]*k
    for _ in range(j):
        big=[next(low)]*k+big+[next(low)]*k
    a,z,y,m=(next(low) for _ in range(4))
    b=[z]*(k-1)+[a]*k+[z]+big+sum(small[::-1],[])
    x=b+[y]*k
    word=tuple(x+[m]*k)
    signs={i:TT for i in word}
    signs.update({z:HT,y:TH,m:HT})
    assert set(Counter(word).values())=={k}
    f,g=(score(word,signs,i)(0) for i in range(2))
    assert f==k+1 and omega(f)<k and 2*g>=len(x)+3
    assert g == k*k+2*k+2+2*k*j
    return g


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use assertions')
    exhaustive()
    cofinite()
    for k in range(2,7):
        print('Single reversal',k,[reverse(k,j) for j in range(6)])
