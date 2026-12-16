"""Check a genuine two-branch witness by the original word recursion."""
from math import gcd, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round8"))
from checks import count, spare
from tree import weak


def data(w):
    return tuple(weak(w, j) for j in range(3))


a = (2, 3, 4, 5, 1, 6, 7, 8, 9)
b = (2, 3, 1, 4, 5, 6, 7, 7, 8)
y = tuple(x + max(b) for x in a) + b + (max(a)+max(b)+1,)
v = y + (max(y)+1,)
assert max(v.count(x) for x in v) <= 2
for name, w in (("A",a), ("B",b), ("Y",y), ("V",v)):
    print(name, w, "H,D,E", data(w), "T", count(w,False))
    assert count(w,False)>0
h,p,e = data(y)
assert count(v,True)==p and p>1 and all(p%i for i in range(2,isqrt(p)+1))
assert e%p==weak(v,1)%p!=0 and gcd(h,p)==1
large = [(i,j,count(v[i:j], True)) for i,j in spare(v) if count(v[i:j], True)>1024]
assert large==[(0,len(v),p),(0,len(a),1099),(len(a),len(a)+len(b),1133)]
print("large spare intervals [i,j) and counts",large)
print("prime",p,"residue",e%p)
constant = 2*h*e-p*(p+h)
assert constant and constant%p
print("padding progression",p,"+",h,"s, fixed numerator",constant)
for s in range(2,20):
    t = s%2
    x = (s-3*t)//2
    z = y
    for r in [1]*x + [2]*t:
        z = tuple(i+1 for i in z)+(1,)*r+(max(z)+2,)
    assert count(z, False)>0
    H,D,E=data(z)
    assert (H,D,E)==(h,p+s*h,e+s*p+h*s*(s+1)//2)
    assert (2*h*E-constant)%D==0
print("padding checks 2 through 19 passed")
