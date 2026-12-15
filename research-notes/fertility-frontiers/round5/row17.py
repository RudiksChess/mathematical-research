"""Emit Lean proofs of seven positive realizability statements for H=17."""
from rectangle import binary, count, lift, tight, Counter
from build_lean import certificate


def middle(u):
    assert binary(u,True)==17
    letters = sorted(x for x,k in Counter(u).items() if k==1)
    if len(letters)%2==0:
        letters = [0,0]+letters
    x = max(u)+1
    w = (x,)+u+(x,)+tight(letters)+(x+1,x+1)
    ranks = {x:i for i,x in enumerate(sorted(set(w)),1)}
    return tuple(ranks[x] for x in w)


words = {
    0: middle(lift((14,13,12,15,15)+tight(list(range(1,12))))),
    1: middle(tight([1]+list(range(1,16)))),
    2: (1,2,1,4,3,3,2,4,5,5),
    4: (2,1,2,4,3,3,1,4,5,5),
    6: middle((2,1,5,3,5,6,4,7)),
    8: middle((2,1,4,3,6,5,6,7)),
    9: (2,1,1,3,2,4,3,4,5,5)
}


if __name__=='__main__':
    for t,w in words.items():
        assert set(Counter(w).values())=={2} and count(w,True)==17 and count(w,False)==t
        name = f'Row17.Case{t}'
        certificate(w,17,t,name,'realized',include_import=t==0)
        print(f'\n#print axioms realized\nend\nend Joint.{name}')
