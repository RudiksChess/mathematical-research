"""Two coprime roots per level with unequal children at every binary split."""
from math import gcd
from collections import Counter
from balanced import join, pad, times, lift, variance, spare, count, weak

if not __debug__:
    raise SystemExit("Keep assertions on")


def direct(w, expected, depth):
    assert max(Counter(w).values())<=2 and count(w,False)>0
    assert [weak(w,i) for i in range(3)]==expected[:3]
    intervals={(i,j):count(w[i:j],True) for i,j in spare(w)
               if count(w[i:j],True)>1024}
    assert len(intervals)==2**(depth+1)-1 and (0,len(w)) in intervals

    def visit(a,b,level):
        inside=[(i,j) for i,j in intervals if a<=i and j<=b and (a,b)!=(i,j)]
        children=[(i,j) for i,j in inside
                  if not any(c<=i and j<=d and (c,d)!=(i,j) for c,d in inside)]
        if level==0:
            assert not children
            return
        assert len(children)==2
        h,g=(intervals[ch] for ch in children)
        assert h!=g and gcd(h,g)==1
        for i,j in children:
            visit(i,j,level-1)

    visit(0,len(w),depth)


def extend(product,avoid=1):
    h,d=product[:2]
    N=variance(product)
    assert gcd(h,d)==1 and N>0
    s=2
    while gcd(d+s*h,2*N*avoid)!=1:
        s+=1
    y=lift(product,s)
    b,D=y[:2]
    assert b==d+s*h and 2*h*D==b*b+3*h*b+N
    assert b%2 and gcd(b,D)==gcd(b,avoid)==1
    return y,s


def run(depth=13,check=3):
    words=[(2,3,4,5,1,6,7,8,9),(2,3,1,4,5,6,7,7,8)]
    pair=[[weak(w,i) for i in range(depth+3)] for w in words]
    assert [x[:3] for x in pair]==[[1099,4124,11203],[1133,4069,10621]]
    print("seeds",*words)
    print("depth leaves shifts bits(H) direct_lengths")
    shifts=(0,0)
    for r in range(depth+1):
        a,b=pair
        assert a[0]!=b[0] and gcd(a[0],b[0])==1
        for x in pair:
            assert x[0]>1024 and x[0]%2 and gcd(x[0],x[1])==1 and variance(x)>0
        if r<=check:
            for w,x in zip(words,pair):
                direct(w,x,r)
            lengths=tuple(map(len,words))
        else:
            lengths="-"
        print(r,2**r,shifts,(a[0].bit_length(),b[0].bit_length()),lengths)
        if r==depth:
            break
        product=times(a,b)
        x,s=extend(product)
        y,t=extend(product,x[0])
        assert s!=t
        pair=[x,y]
        shifts=(s,t)
        if r<check:
            joined=join(*words)
            words=[pad(joined,i) for i in shifts]
            words=[w+(max(w)+1,) for w in words]


if __name__=="__main__":
    run()
