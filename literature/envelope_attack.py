"""Check every degree on the same completed witnesses, including zero support."""
from fractions import Fraction
from itertools import product
from math import comb

import completion_attack as replay

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def trial(k, c, primes):
    replay.target = k
    # The constructor calls this once at each endpoint of its final word.
    final = []

    def record(w, cap, depth):
        if len(w) == 3*k and cap == 1:
            final.append(replay.table(w, 2).all_cuts())
        return replay.cuts(w, cap, depth)

    replay.model.direct = record
    n = 3*k
    d = n-2+2*c
    refs = [comb(d, n-1-j) for j in range(n)]
    weak = (0, 1, 2, 5, n-1, n, 2*n)
    odd = [i for i in range(1, k+1, 2) if k <= 16*(c+1)*i <= 2*k]
    assert odd
    endpoint = None
    ratios = []
    for pars in product(odd, repeat=max(2*c-1, 0)):
        h, m, pair = replay.model.build(k, [(1,)]*c, pars, primes)
        assert len(final) == 1
        row = final.pop()
        if endpoint is None:
            endpoint = pair
        assert endpoint == pair and row[0] == m and k*2 > h
        # The families used below have h=4,6,9,12 or 18 and known optimum c.
        assert (h,c) in {(4,0), (6,1), (9,2), (12,1), (18,2)}
        assert all(bool(x) == bool(y) for x,y in zip(row, refs, strict=True))
        samples = [Fraction(x,y) for x,y in zip(row, refs) if y]
        ratios.append((min(samples), max(samples)))
        for s in weak:
            f = sum(comb(s+1,j+1)*x for j,x in enumerate(row))
            g = comb(d+s+1,n)-comb(d,n)
            assert min(samples)*g <= f <= max(samples)*g
        assert row[-1] == refs[-1] == 1
    print("K",k,"h",h,"c",c,"words",len(ratios),"degrees",n*len(ratios),
          "weak",len(weak)*len(ratios),"min",min(x for x,_ in ratios),
          "max",max(y for _,y in ratios),flush=True)


if __name__ == '__main__':
    for size in (31, 32, 80):
        for case in ((0,[2,2]),(1,[2]),(1,[2,2]),(2,[]),(2,[2])):
            trial(size,*case)
