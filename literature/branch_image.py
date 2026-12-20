"""Exhaust the normalized degree-four image of three ordinary donors mod 25."""
from math import comb
from branch_higher import core, ghost, det

if not __debug__:
    raise SystemExit("Assertions required")


def row(q):
    w = ghost(core(q, 5), 25)
    return [(w[i] - (-1)**(i-1)*w[1]) % 25 for i in (2, 3, 4)]


def main():
    donors = [253, 257, 9]
    rows = [row(q) for q in donors]
    print("Donors", donors, "rows", rows, "det mod 5", det(rows) % 5)
    assert det(rows) % 5
    assert row(251) == [0, 0, 0]
    seen = set()
    for i in range(100):
        for j in range(25):
            for k in range(25):
                h = pow(253, i, 25)*pow(257, j, 25)*pow(9, k, 25) % 25
                x, y, z = [(i*a+j*b+k*c) % 25 for a, b, c in zip(*rows)]
                assert (z-(pow(h, 4, 25)-1)//5-4*x-3*y) % 5 == 0
                seen.add((h, x, y, z))
    assert len(seen) == 20*25*25*5
    print("Distinct ordinary records", len(seen), "max length", 99+24+24)
    assert [comb(25, i) % 25 for i in range(6)] == [1, 0, 0, 0, 0, 5]
    for h in range(25):
        if h % 5:
            assert len({5*h*k % 25 for k in range(5)}) == 5
    print("Padding by 25 gives exactly five distinct lifts per attainable prefix.")
    for c in range(5):
        count = len(seen)*(c+1)*25*5
        assert count*25 == (c+1)*20*25**5
        print("Budget", c, "attainable", count, "out of", 20*25**5)


def saturation():
    donors = {(q % 25, *row(q)) for q in range(9, 259, 2) if q % 5}
    assert len(donors) == 100 and (1, 0, 0, 0) in donors
    w = ghost([1, 0, 1, -1, 1, -1], 25)
    shifts = [(5*w[i]) % 25 for i in (2, 3, 4)]
    print("Translation for five matched choices", shifts)
    t = {(1, 0, 0, 0)}
    for r in range(1, 17):
        t = {(h*g % 25, (x+a) % 25, (y+b) % 25, (z+c) % 25)
             for h,x,y,z in t for g,a,b,c in donors}
        a,b,c = shifts
        union = set(t)
        sizes = [len(t)]
        for step in (1, 2, 3):
            union.update((h, (x+step*a) % 25, (y+step*b) % 25, (z+step*c) % 25)
                         for h,x,y,z in t)
            sizes.append(len(union))
        print("r", r, "coset sizes for 1 to 4 translates", sizes)
        if r == 15:
            assert sizes == [61860, 62230, 62420, 62490]
            missing = [(h,x,y,z) for h in range(1,25) if h%5
                       for x in range(25) for y in range(25) for z in range(25)
                       if (z-(pow(h,4,25)-1)//5-4*x-3*y)%5 == 0 and
                       (h,x,y,z) not in union]
            assert len(missing) == 10
            assert ghost([3,0,10,15,7],25) == [0,0,15,15,1]
            assert (3,15,15,1) in missing
            print("Missing records in A=0 at length 15", missing)
    assert len(t) == 62500


if __name__ == "__main__":
    main()
    saturation()
