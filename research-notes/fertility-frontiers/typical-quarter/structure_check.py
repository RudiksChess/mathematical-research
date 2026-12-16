"""Check exact compressed defect on abstract matrices and actual words."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round8"))
from checks import count, words, blocks
from tree import weak

def defect(w):
    # Minimum number of nonempty T-positive pieces minus one.
    n = len(w)
    e = [-1]
    for j in range(1,n+1):
        e.append(1 + min(e[i] for i in range(j) if count(w[i:j],False)))
    return e[-1]

def packing(d, r, c, b):
    n = min(c,(r+b)//2)
    if n and d-n == 1 and r == n:
        n -= 1
    return n

def profile(w):
    m=w[-1]
    a=w.count(m)
    if a==len(w):
        return 0, int(a==1), 0
    v=w[:-a]
    roots=[v[i:j] for i,j in blocks(v, True)]
    if len(roots)==a+1:
        return region([w]),int(a==1),0
    e=region(roots)
    return max(0,e-1),int(a==1),int(a==1 and e==0)

def region(roots):
    rest=roots.copy()
    d=E=r=c=b=j=0
    while rest:
        w=rest.pop()
        a=w.count(w[-1])
        v=w[:-a]
        ch=[v[i:k] for i,k in blocks(v, True)]
        if len(ch)==a+1:
            b+=int(a==1)
            j+=int(a==2)
            rest.extend(ch)
        else:
            x,u,h=profile(w)
            d+=1
            E+=x
            r+=u
            c+=h
    assert d==len(roots)+b+2*j
    return max(0,E+len(roots)-1+j-packing(d,r,c,b))

def bounds():
    positive=sharp=state=0
    for n in range(1,9):
        for w in words(n):
            if not count(w,True):
                continue
            positive+=1
            e=defect(w)
            bound=region([w])
            assert bound<=e
            sharp+=int(bound==e)
            state+=int(e>0 and bound>0)
        count.cache_clear()
    print("H-positive words through length 8:",positive,
          "tight:",sharp,"positive lower bounds:",state)

@lru_cache(None)
def match(other, unique, donors, binaries, triples, height=0, prev=False):
    """Maximum legal matches over full postorders by a small exhaustive recursion."""
    moves=[]
    if other:
        moves.append(match(other-1,unique,donors,binaries,triples,height+1,False))
    if unique:
        moves.append(match(other,unique-1,donors,binaries,triples,height+1,True))
    if donors:
        moves.append(match(other,unique,donors-1,binaries,triples,height+1,True))
        if prev:
            moves.append(1+match(other,unique,donors-1,binaries,triples,height+1,False))
    if height>=2 and binaries:
        moves.append(match(other,unique,donors,binaries-1,triples,height-1,True))
    if height>=3 and triples:
        moves.append(match(other,unique,donors,binaries,triples-1,height-2,False))
    if not moves:
        assert other+unique+donors+binaries+triples==0
        return 0
    return max(moves)

def schedules():
    cases=edge=0
    for d in range(1,15):
        for R in (1,2):
            for j in range((d-R)//2+1):
                b=d-R-2*j
                for r in range(d+1):
                    for c in range(r+1):
                        cases+=1
                        n=packing(d,r,c,b)
                        edge+=int(n<min(c,(r+b)//2))
                        assert n==match(d-r,r-c,c,b,j)
    print("postorder profiles through 14 atoms:",cases,
          "requiring bootstrap correction:",edge)

def construct(atoms,b,j):
    # An entry consists of a word and its minimum-defect profile.
    d=len(atoms)
    E,r,c=map(sum,zip(*(x[1] for x in atoms)))
    n=packing(d,r,c,b)
    eligible=[i for i,(_,(_,_,h)) in enumerate(atoms) if h]
    donors=eligible[:n]
    starters=[i for i,(_,(_,u,_)) in enumerate(atoms) if u and i not in donors][:n]
    left=[i for i in range(d) if i not in donors+starters]
    w=()
    def lower(A, B):
        return tuple(v+max(B) for v in A)+B
    def attach(A, B):
        assert A[-1]==max(A) and A.count(A[-1])==1
        assert len(B)>1 and B[-1]==max(B) and B.count(B[-1])==1
        k=max(B[:-1])
        return tuple(v+k for v in A)+B[:-1]+(k+A[-1],)
    for i,h in zip(starters,donors):
        w=lower(w,attach(atoms[i][0],atoms[h][0]))
    for i in left:
        w=lower(w,atoms[i][0])
    for h in donors[len(starters):]:
        w+=(max(w)+1,)
        w=attach(w,atoms[h][0])
        b-=1
    for a in [1]*b+[2]*j:
        w+=(max(w)+1,)*a
    assert max(Counter(w).values())<=2
    return w,E,n

def multiply(A,B):
    return tuple(sum(A[i]*B[j-i] for i in range(j+1)) for j in range(len(A)))

def verify_words():
    samples=((1,),(1,1),(1,2),(4,3,2,5,5,1,6,6),(5,4,3,6,6,2,1,7,7,8))
    atom=[(w,profile(w)) for w in samples]
    assert [p for w,p in atom]==[(0,1,0),(0,0,0),(0,1,1),(1,0,0),(1,1,0)]
    cases=debt=0
    for d in range(1,6):
        for R in (1,2):
            for j in range((d-R)//2+1):
                b=d-R-2*j
                for atoms in combinations_with_replacement(atom,d):
                    w,E,n=construct(atoms,b,j)
                    assert len(tuple(blocks(w,True)))==R
                    assert defect(w)==max(0,E+R-1+j-n)
                    assert region([w[i:k] for i,k in blocks(w,True)])==defect(w)
                    jet=(1,0,0,0) if R==1 else (0,1,-1,0)
                    for _ in range(j):
                        jet=multiply(jet,(1,-1,1,0))
                    for a,_ in atoms:
                        jet=multiply(jet,tuple(weak(a,i) for i in range(4)))
                    assert jet==tuple(weak(w,i) for i in range(4))
                    for label in range(R,3):
                        u=w+(max(w)+1,)*label
                        assert count(u,True)>0
                        assert defect(u)==max(0,E+R-2+j-n)
                        assert region([u])==defect(u)
                    cases+=1
                    debt+=int(E>0 and n>j)
                    count.cache_clear()
                    weak.cache_clear()
    print("constructed forests through five atoms:",cases,
          "with positive defect atoms and excess matches:",debt)


def witnesses():
    for final,p,t,target in [
        ("21234",1583,4,278),("331245",2011,2,885),("2121334",2039,1,1145)
    ]:
        # A singleton, two donors and a doubled spare of defect one.
        atoms=[tuple(map(int,s)) for s in ("1","12","443255166",final)]
        w,E,n=construct([(a,profile(a)) for a in atoms],1,1)
        assert (E,n)==(1,2)
        assert count(w,True)>0 and count(w,False)==t
        v=w+(max(w)+1,)
        assert weak(w,1)==count(v,True)==p
        assert weak(w,2)%p==weak(v,1)%p==target
        print(f"prime {p}, residue {target}, prefix {w}")
        print("prefix H, D, E, T:",weak(w,0),weak(w,1),weak(w,2),count(w,False))

if __name__=="__main__":
    bounds()
    schedules()
    verify_words()
    witnesses()
