"""Add balanced subtrees inside the two-choice construction, preserving four cuts."""
import sys
from pathlib import Path
from math import gcd
from cube import build, cuts, donor, tight, join, lift
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'audit'))
from balanced import times,weak
from distinct import direct,extend

if not __debug__:
    raise SystemExit("Enable assertions")

def run(depth=10):
    seeds,x,delta=build()
    words=[(2,3,4,5,1,6,7,8,9),(2,3,1,4,5,6,7,7,8)]
    pair=[[weak(w,i) for i in range(depth+4)] for w in words]
    print('depth leaves count-bits donor-bits shift direct-lengths')
    for i in range(1,depth+1):
        t=times(*pair)
        left,s=extend(t,x[0])
        right,z=extend(t,x[0]*left[0])
        assert gcd(left[0],right[0])==1
        pair=[left,right]
        m=left[0]
        base=times(x,left)
        assert gcd(*base[:2])==1
        q,v=extend(base,abs(delta)*m)
        assert gcd(q[0],delta*m)==1
        lengths='-'
        if i<=3:
            words=[lift(join(join(*words),tight(j))) for j in (s,z)]
            for w,expected in zip(words,pair):
                direct(w,expected,i)
            lengths=[]
            for digit,w in enumerate(seeds):
                u=lift(join(join(w,words[0]),tight(v)))
                lengths.append(len(u))
                assert cuts(u,True,2)==(q[0],q[1],q[2]+digit*m*delta)
                assert cuts(u,False,0)[0]>0
        print(i,2**i,m.bit_length(),q[0].bit_length(),v,lengths)

if __name__=='__main__':
    run()
