from functools import cache
@cache
def f(w,h):
 if not w:return 1
 if max(w)>w[-1]:return 0
 return sum(f(w[:i],h)*f(w[i:-1],h) for i in range(len(w)) if w[-1] not in (w[:i] if h else w[i:-1]))
def d(w,h):return sum(f(w[:i],h)*f(w[i:],h) for i in range(len(w)+1))

def ws(n):
 if not n:yield ();return
 for w in ws(n-1):
  x=max(w,default=-1)
  for v in range(x+1):
   if w.count(v)==1:yield w+(v,)
  for v in range(x+2):yield tuple(t+(t>=v) for t in w)+(v,)
def delta(w):return sum((x<y)-(x>y) for x,y in zip(w,w[1:]))

for n in range(1,8):
    seen = [0,0,0]
    for w in ws(n):
        t = f(w, False)
        if not t: continue
        b = delta(w)
        assert b >= 0
        if b <= 2: seen[b] += 1
        if b == 0: assert t == 1
        if b == 1: assert t <= n and 2*d(w,False) == t*(2*n+3-t)
        if b == 2 and t > 1 and all(t%k for k in range(2,int(t**.5)+1)):
            assert t <= 2*n
    print(n,seen)
    f.cache_clear()
