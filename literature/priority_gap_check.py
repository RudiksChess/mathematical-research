"""Independent test of W_a(B) by forward sorting every distinct input.
Tuples of cut coefficients run from degree zero to length minus one.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb

def rank(w):
    ranks = {v:i for i,v in enumerate(sorted(set(w)))}
    return tuple(ranks[v] for v in w)

def inputs(w):
    counts = Counter(w)
    a = []
    def generate():
        if len(a) == len(w):
            yield a
            return
        for x in counts:
            if counts[x]:
                counts[x] -= 1
                a.append(x)
                yield from generate()
                a.pop()
                counts[x] += 1
    yield from generate()

def forward(w, m):
    stack, out = [], []
    for x in w:
        while stack and (stack[-1]<x or
            (stack[-1]==x and len(stack)>=m and stack[-m]==x)):
            out.append(stack.pop())
        stack.append(x)
    out.extend(reversed(stack))
    return tuple(out)

@cache
def counts(w):
    result = [Counter() for m in range(3)]
    for v in inputs(w):
        for m in range(1,4):
            result[m-1][forward(v,m)] += 1
    return result

@cache
def cuts(w,m):
    a = [0]*len(w)
    for i in range(1,len(w)+1):
        front = rank(w[:i])
        ways = counts(tuple(sorted(front)))[m-1][front]
        if i==len(w):
            a[0]=ways
        else:
            for j,v in enumerate(cuts(rank(w[i:]),m)):
                a[j+1] += v*ways
    return tuple(a)

def shift(a,n):
    return tuple(sum(v*comb(n,i-j) for j,v in enumerate(a) if j<=i)
                 for i in range(len(a)+n))

def test(b,a,high):
    stem = (2,1) if a==1 else (3,2,4,1)
    gap = tuple(v+max(stem)+1 for v in b) if high else b
    if not high:
        stem = tuple(v+max(gap) for v in stem)
    x = max(gap+stem)+1
    w = rank(stem+(x,)+gap+(x,x))
    bx = b+(max(b)+1,)*2
    for m in range(1,4):
        if m==1:
            rhs = shift(cuts(b,m),a+4)
        else:
            rhs = (0,)+shift(cuts(bx,m),a+1)
            if m==2:
                beta = cuts(b,m)[0]
                rhs = tuple(v+beta*comb(a+2,i+1) for i,v in enumerate(rhs))
        assert cuts(w,m)==rhs, (w,m,cuts(w,m),rhs)

gaps = [b for n in range(1,4) for b in product(range(n),repeat=n) if rank(b)==b]
for b in gaps:
    for high in (False, True):
        test(b,1,high)
for high in (False, True):
    test((0,),3,high)
print(len(gaps),'gaps through length 3 with a=1 and singleton with a=3, both orders pass')
b = (2,1,0,3,3)
print('additional gap',b,'tortoise and middle',cuts(b,1),cuts(b,2))
test(b,1,False)
print('additional test passes')

# U1=3, s=2, gap=4, x=5, U_b=1, J uses 6, Q uses 7.
for b in ((4,), (4,4)):
    w = (3,2,5) + b + (5,5)
    e = (7,) + w + (1,6,7)
    middle = cuts(e,2)
    beta, gamma = cuts(b,2)[0],cuts(b+(5,5),2)[0]
    print(b, middle[:2],beta,gamma,flush=True)
    assert middle[:2] == (0,15*beta+gamma)
