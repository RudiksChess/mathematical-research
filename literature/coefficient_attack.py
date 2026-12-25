"""Single-coefficient comparisons on small independent interval-DP examples."""
from itertools import product, combinations

from completion_attack import Table, reset
from profile_windows import build

if not __debug__:
    raise SystemExit("Assertions required")


def run(k,gaps,primes,t,h,boxes):
    records=[]
    endpoints=None
    for values in product(*boxes):
        word,delays=build(k,gaps,primes,t,values)
        left,mid,right=(Table(word,cap).all_cuts() for cap in (1,2,3))
        assert (left[0],mid[0],right[0])==(1,0,h)
        if endpoints is None:
            endpoints=left,right
        assert endpoints==(left,right)
        records.append((values,delays,mid[::-1]))
        reset()
    comparisons=0
    cutoff=(3*k-1)//2
    worst=0
    for (p,d,x),(q,e,y) in combinations(records,2):
        assert p<q
        j=next(i for i in range(len(p)) if p[i]!=q[i])
        r=d[j]
        assert r<e[j] and x[:r]==y[:r]
        worst=max(worst,r)
        for i in range(r,cutoff+1):
            comparisons+=1
            assert x[i]<y[i],(h,p,q,i,r,x[i]-y[i])
    assert worst<=cutoff
    print("K",k,"h",h,"tuples",len(records),"strict comparisons",comparisons,
          "all distinguished individually at each reversed index",worst,"through",cutoff,
          flush=True)


if __name__=="__main__":
    a=(1,)
    b=(3,2,1,4,4)
    box=(1,5)
    run(35,[a],[2],0,6,[box]*2)
    run(41,[a],[2,2],0,12,[box]*3)
    run(53,[a],[2,2,2],0,24,[box]*4)
    run(61,[a,a],[],0,9,[box,box,(17,21),box])
    run(59,[a,a],[2],0,18,[box]*5)
    run(68,[b],[2,2,2],1,128,[box]*3)
    run(70,[a,b],[2,2],1,192,[box]*5)


    # A deliberate negative control at the low-degree edge excluded by the claim.
    colliding = []
    for pars in ((1,17), (5,3)):
        w, _ = build(48, [(1,)], [2], 0, pars)
        t, m, h = (Table(w,j).all_cuts() for j in (1,2,3))
        assert (t[0], m[0], h[0], m[1]) == (1, 0, 6, 132)
        colliding.append((t, h, m))
        reset()
    p, q = colliding
    assert p[:2] == q[:2] and p[2] != q[2]
    first = next(j for j, (x, y) in enumerate(zip(p[2][::-1], q[2][::-1])) if x != y)
    assert first == 6
    print("K 48 h 6 common endpoints, equal linear coefficient 132, first reversed difference", first)
