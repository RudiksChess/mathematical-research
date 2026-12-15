"""Check arbitrary-profile free-gap and template formulas by independent enumeration.

Profiles list positive multiplicities in descending letter order. Run
python3 -B profile.py for all normalized, nonempty words of sizes <= 7.
"""
from collections import Counter, defaultdict
from math import comb, factorial, prod


def compositions(n):
    if n==0:
        yield ()
    for a in range(1,n+1):
        for tail in compositions(n-a):
            yield (a,)+tail


def words(profile):
    remaining=list(profile)
    def generate(word):
        if not any(remaining):
            yield word
        for i,x in enumerate(remaining):
            if x:
                remaining[i]-=1
                yield from generate(word+(len(profile)-i,))
                remaining[i]+=1
    return generate(())


def sort(w,hare):
    out,stack=[],[]
    for a in w:
        while stack and (stack[-1]<a or (stack[-1]==a and not hare)):
            out.append(stack.pop())
        stack.append(a)
    return tuple(out+stack[::-1])


def prefix(profile):
    k=max(profile)
    f,B,U=1,1,1
    for i,a in enumerate(profile):
        if f>=k:
            return i,f,B,U
        g=min(f,a)
        B*=comb(f,g)*comb(a-1,g-1)
        U*=comb(f+a-1,a)
        f+=g
    return len(profile),f,B,U


def insertion(profile):
    hist={1:1}
    for k in profile:
        new=Counter()
        for f,c in hist.items():
            for r in range(1,min(f,k)+1):
                new[f+r]+=c*comb(f,r)*comb(k-1,r-1)
        hist=new
    return hist


def check(profile):
    m,f,B,U=prefix(profile)
    top=insertion(profile[:m])
    assert f==max(top) and B==top[f] and sum(top.values())<=U<=4**(f-1)*B
    L=sum(profile[m:])
    A=factorial(L)//prod(factorial(r) for r in profile[m:])
    counts=Counter()
    matrix=defaultdict(Counter)
    cutoff=len(profile)-m
    for x in words(profile):
        h=sort(x,True)
        if h!=sort(x,False):
            continue
        counts[h]+=1
        # Upper letters and their absolute positions uniquely identify a template.
        key=tuple((i,v) for i,v in enumerate(x) if v>cutoff)
        matrix[h][key]+=1
    actual=sum(counts.values())
    assert actual==sum(insertion(profile).values())
    assert B*A<=actual<=U*comb(L+f-1,f-1)*A
    # Number of templates per target bounded by tree shapes, group lengths, slot lengths.
    limit=comb(L+f-1,f-1)*sum(4**j*comb(sum(profile[:m]),j) for j in range(f))
    assert max(map(len,matrix.values()))<=limit
    # Compare the moments of each template vs. full counts.
    support=sum(len(row) for row in matrix.values())
    square=sum(x*x for row in matrix.values() for x in row.values())
    assert len(counts)<=support<=limit*len(counts)
    assert square<=sum(x*x for x in counts.values())<=limit*square
    return actual,len(counts),sum(x*x for x in counts.values())


if __name__=="__main__":
    print('size','profiles','agreeing_inputs','support','square_sum',sep='\t')
    for n in range(1,8):
        result=[check(prof) for prof in compositions(n)]
        print(n,len(result),*map(sum,zip(*result)),sep='\t')
