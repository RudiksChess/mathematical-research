"""Check classification.build at every degree using independent interval tables.

Run beside classification.py with python3 -B completion_attack.py
or set PYTHONPATH to the literature directory. Standard library only.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

import classification as model

if not __debug__:
    raise SystemExit("Assertions must be enabled")


class Table:
    """Intervals [i,j), indexed by positions, with no calls to model's DP."""
    def __init__(self, w, cap):
        self.w = w
        self.cap = cap
        n = len(w)
        self.f = [[0]*(n+1) for _ in range(n+1)]
        for i in range(n+1):
            self.f[i][i] = 1
        # Compute by right endpoint, shorter suffixes first. All weak-slot
        # subqueries end strictly before j. Reading a new maximum flushes
        # the smaller gaps. At cap one, split at the last input maximum.
        for j in range(1,n+1):
            x = w[j-1]
            roots = []
            for i in range(j-1,-1,-1):
                if w[i] > x:
                    break
                if w[i] == x:
                    roots.append(i)
                a = len(roots)
                if cap == 1:
                    k = j-1 if a == 1 else roots[1]
                    lo = i if a == 1 else k+1
                    self.f[i][j] = sum(self.f[i][r]*self.f[r][j-1]
                                       for r in range(lo,j))
                elif roots[-1] == j-a:
                    self.f[i][j] = self.weak(i,j-a,min(a,cap)+1)
                elif cap == 2 and a == 3 and roots[1] == j-2:
                    k = roots[2]
                    self.f[i][j] = self.weak(i,k,3)*self.f[k+1][j-2]

    @lru_cache(None)
    def weak(self,i,j,s):
        if s == 1:
            return self.f[i][j]
        return sum(self.f[i][r]*self.weak(r,j,s-1)
                   for r in range(i,j+1) if self.f[i][r])

    def all_cuts(self):
        # Ordinary nonempty blocks, assembled by the last cut. Row j is
        # indexed by number of pieces, so no binomial inversion is used.
        n = len(self.w)
        rows = [[0]*(n+1) for _ in range(n+1)]
        rows[0][0] = 1
        for j in range(1,n+1):
            for i in range(j):
                a = self.f[i][j]
                if a:
                    for r in range(i+1):
                        rows[j][r+1] += a*rows[i][r]
        return tuple(rows[n][1:])


@lru_cache(None)
def table(w,cap):
    return Table(w,cap)


def reset():
    table.cache_clear()
    Table.weak.cache_clear()


def cuts(w,cap,depth):
    record = table(w,cap).all_cuts()
    if len(w) == 3*target:
        assert len(Counter(w)) == target and set(Counter(w).values()) == {3}
        assert len(record) == 3*target and record[-1] == 1
        return record
    return record[:depth+1]


# Reuse just the word generator and predicted product. Replace every count,
# weak cut and direct polynomial callback in the classification checker.
model.direct = cuts
model.counts = lambda w,m: table(w,m).f[0][-1]
model.slots = lambda w,s,m: table(w,m).weak(0,len(w),s)
model.clear = reset


def audit(k,blocks,passives):
    global target
    target = k
    pairs = [model.active(w) for w in blocks]
    slack = len(blocks)+len(passives)-2-sum(t for p,t in pairs)
    assert slack >= 0
    m = max(0,2*len(blocks)-1)
    parameters = list(product((1,3), repeat=m))
    if m:
        parameters += [(5,)*m]
    values = set()
    previous = None
    for params in parameters:
        h,mid,record = model.build(k,blocks,params,passives)
        assert len(record) == 2 and all(len(r) == 3*k for r in record)
        if previous is not None:
            assert record == previous
        previous = record
        values.add(mid)
    print("K",k,"pairs",pairs,"passive",passives,"slack",slack,
          "words",len(parameters),"H",h,"distinct M",len(values),
          "range",min(values),max(values),"endpoint degree",3*k-1,flush=True)


if __name__ == "__main__":
    # Negative control for the tempting sample constant D=4.
    # The gap has hare order 1 and M=0, so no active entry is charged.
    from math import comb
    w = (10,5,4,6,3,7,2,8,1,9,9,1,9,10,10)
    assert Table(w,1).all_cuts()[0] == 1
    assert Table(w,3).all_cuts()[:2] == (0,137)
    assert Table(w[1:-2],3).all_cuts()[:2] == (0,18)
    assert Table(w[1:-2],2).all_cuts()[0] == 0
    observed = Table(w,2).all_cuts()[-12]
    naive = comb(13,11) + 4*comb(13,10)
    assert observed == 1449 > naive == 1222
    print("Negative control D=4:",observed,">",naive)
    reset()
    unit = (1,)
    t1 = (3,2,1,4,4)
    t2 = model.join(t1,t1,1)
    assert model.active(t2)[1] == 2
    audit(15,[],[2,2])
    audit(21,[],[2,3,2])
    audit(22,[unit],[2])
    audit(29,[unit,unit],[])
    audit(38,[(2,1,2,2),t1],[3])
    audit(42,[unit,t1],[2,2])
    audit(49,[t2],[2,2,2])
    audit(56,[unit,t2],[2,3,2])
    audit(52,[unit,t1,unit],[])
    audit(63,[unit,unit,t2],[2,2])
    audit(62,[t1,t1,unit],[2])
