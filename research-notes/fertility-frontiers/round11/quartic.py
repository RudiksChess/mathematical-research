"""Check the third-moment identity by direct polynomial arithmetic."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'round10'))
from polynomials import base, step


def data(p):
    b = sum(p)
    d = sum(j*c for j,c in enumerate(p))
    mean = Q(d, b)
    v = sum(c*(j-mean)**2 for j,c in enumerate(p))
    third = sum(c*(j-mean)**3 for j,c in enumerate(p))
    return b,d,v/2,third


def check():
    choices = [(d,s,()) for s in range(5) for d in range(2)
               if s >= d and (d or s != 1)]
    total = 0
    for first, second in product(choices, repeat=2):
        p = step(step(base,first),second)
        b,d,k,t = data(p)
        for mode, s, _ in choices:
            q = step(p,(mode,s,()))
            a,d1,v1,_ = data(q)
            r = k+mode*b
            assert a == d+s*b
            assert 2*b*d1 == a*a+3*a*b+2*b*r
            assert 2*a*v1 == (Q(a**4,12*b*b)-Q(a*a,12)
                              +Q(a*a,b)*r+a*t/3-r*r)
            total += 1
    print("Third-moment identities", total)


if __name__ == "__main__":
    check()
