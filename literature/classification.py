"""Direct finite checks for middle-classification.md. No packages required."""
from collections import Counter
from math import prod

from middle_power import Q,clear,counts,direct,join,slots,tight
from small import unit


def active(B):
    t = next(i for i in range(len(B)) if slots(B,i+1,1))
    assert slots(B,t+1,1)==1 and slots(B,2,3) and counts(B,2)
    return slots(B,3,3),t


def build(K,blocks,params,passives):
    pieces=[]
    h,m,t_total=1,1,0
    for i,B in enumerate(blocks):
        a=params[0] if i==0 else params[2*i-1]
        p,t=active(B)
        h*=p
        t_total+=t
        left=tuple(x+max(B)+1 for x in unit(a))
        x=max(left)+1
        w=left+(max(B)+1,x)+B+(x,x)
        beta=counts(B,2)
        gamma=slots(B,3,2)
        if i>0:
            b=params[2*i]
            w=Q(join(w,unit(b),1))
            m*=beta*(a+2)*(a+2*b+7)//2+gamma
        else:
            m*=beta*(a+2)
        pieces.append(w)
    for p in passives:
        pieces.append(Q(unit(p-1)))
        h*=p
        m*=p
    if not blocks:
        m=0
    assert len(pieces)>=t_total+2
    w=pieces[0]
    for v in pieces[1:]:
        w=join(w,v,1)
    for _ in range(t_total):
        w+=(max(w)+1,)
    for _ in range(len(pieces)-2-t_total):
        w=join(w,(1,),2)
    assert counts(w,1)==1
    assert direct(w,2,1)==(0,m)
    assert direct(w,3,2)==(0,0,h)
    freq=Counter(w)
    c=Counter(freq.values())
    d=max(5,c[2]+3)
    if d%2==0:
        d+=1
    gap=K-d-c[3]-1-c[1]
    assert gap>=0
    if gap%2:
        w=join(w,(1,1),1)
    for _ in range(gap//2):
        w=join(w,(1,),1)
    while list(Counter(w).values()).count(2)<d:
        w=Q(w)
    freq=Counter(w)
    s=sorted(x for x,c in freq.items() if c==1)
    e=sorted(x for x,c in freq.items() if c==2)
    assert len(s)==K-d-c[3]-1 and len(e)==d and e[-2]>max(s)
    i=2 if len(s)%2 else 1
    final=w+tight(s+e[i:-1])+tight(s+e[:i])+(e[-1],)+(max(w)+1,)*3
    assert len(final)==3*K and set(Counter(final).values())=={3}
    assert tuple(counts(final,j) for j in (1,2,3))==(1,m,h)
    endpoint=tuple(direct(final,j,4) for j in (1,3))
    clear()
    return h,m,endpoint


def case(K,blocks,passives):
    c=len(blocks)
    rows=[(1,)*(2*c-1)]
    if c:
        rows.extend([(3,)*(2*c-1),(5,)+(1,)*(2*c-2)])
    ref=None
    mids=[]
    for params in rows:
        h,m,record=build(K,blocks,params,passives)
        if ref is None:
            ref=record
        assert record==ref
        mids.append(m)
    print("K",K,"pairs",list(map(active,blocks)),"passive",passives,"H",h,"M",mids)


if __name__=='__main__':
    one=(1,)
    yp=(2,1,2,2)
    two=(3,2,1,4,4)
    large=(2,1,3,3,1,4)
    case(15,[],[2,2])
    case(22,[one],[2])
    case(29,[one,one],[])
    case(30,[two],[2,2])
    case(32,[large],[2])
    case(34,[one,yp],[2])
    case(38,[yp,two],[3])
    case(42,[one,two],[2,2])
