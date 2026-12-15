"""Exhaustive checks of the two-step rearrangement inequality on finite ranges."""
from math import comb
from collections import Counter


def step(c,k):
    y=Counter()
    for f,v in c.items():
        for g in range(1,min(f,k)+1):
            y[f+g]+=v*comb(f,g)*comb(k-1,g-1)
    return y


def check():
    n=0
    for f in range(1,31):
        for a in range(1,21):
            for b in range(a+1,21):
                u=step(step({f:1},a),b)
                v=step(step({f:1},b),a)
                assert all(u[k]>=v[k] for k in v)
                assert u[f+3]-v[f+3]==f*(b-a)
                n+=1
    return n


if __name__=='__main__':
    print(check(),"two-step checks passed.")
