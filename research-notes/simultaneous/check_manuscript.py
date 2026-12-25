"""Check the manuscript examples with the independent inverse recurrence.

Run with Python 3.10+ in a checkout of mathematical-research. Standard library.
"""
import ast
from collections import Counter
from math import comb
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'literature'))
from middle_power import direct, family, clear, counts, slots, join
from small import unit


def examples():
    tree=ast.parse((HERE/'make_figure.py').read_text())
    rows=next(ast.literal_eval(node.value) for node in tree.body
              if isinstance(node,ast.Assign) and node.targets[0].id=='data')
    assert len(rows)==2
    endpoints=[]
    for word,(n,k,j),expected in zip(rows,[(5,1,1),(3,3,2)],
                                      [(9,351,6708),(10,385,7270)]):
        assert Counter(word)==Counter({i:3 for i in range(1,16)})
        assert family(n,k,j,[])[0]==word
        t,m,h=[direct(word,a,len(word)-1) for a in (1,2,3)]
        assert t[:3]==(1,44,946) and h[:3]==(9,360,7035)
        assert m[:3]==expected
        assert t==tuple(comb(44,i) for i in range(45))
        endpoints.append((t,h))
        print("Figure 1",len(word),"letters, counts",t[0],m[0],h[0])
        clear()
    assert endpoints[0]==endpoints[1]
    print("All 45 nonempty cut coefficients agree at both endpoints.")


def gap_checks():
    for pattern,p,t in [('1',3,0),('21122',25,0),('21333',49,0),('32144',16,1)]:
        w=tuple(map(int,pattern))
        assert counts(w,2)>0 and slots(w,2,3)>0
        assert slots(w,3,3)==p
        assert all(slots(w,i+1,1)==0 for i in range(t))
        assert slots(w,t+1,1)==1
        print("Retained gap",pattern,p,t)
    for n in range(1,16):
        w=join((2,1,1,2,2),unit(n),1)
        assert counts(w,1)==1 and counts(w,2)==1
        assert slots(w,2,3)>0 and slots(w,3,3)==25+6*(n+1)
    print("Progression 25 + 6(n+1) checked for n=1..15.")


def branch_checks():
    # Coordinates of the two CRT obstruction targets of branch-global.md.
    for f,target in [([101,0,600,100,828],(3,0,14,28)),
                     ([1,0,200,325,953],(1,0,7,26))]:
        assert [v%25 for v in f]==[1,0,0,0,3]
        w=[0]
        for i in range(1,5):
            w.append((i*f[i]-sum(f[i-j]*w[j] for j in range(1,i)))*
                     pow(f[0],-1,49)%49)
        a,b,c=[w[i]+(-1)**i*w[1] for i in (2,3,4)]
        assert (f[0]%49,(a-8)%49,(b+12)%49,(a+4*b+2*c+24)%49)==target
        print("Residual record modulo 49",target)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    examples()
    gap_checks()
    branch_checks()
