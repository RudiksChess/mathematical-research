"""Independent checks for branch-seven.md. Python 3.9+, standard library only."""
from fractions import Fraction
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O")

A = (1, -1, 2, -2, 3, -3)
LENGTHS = (84, 80, 77, 74, 71, 68, 65, 62, 59, 56, 54)
EXPECTED = (
    (0, 0, 0, (1, 6, 5), 6),
    (0, 0, 0, (1, 6, 5), 6),
    (7, 30, 37, (1, 1, 2), 0),
    (7, 47, 37, (1, 1, 2), 0),
    (22, 36, 39, (1, 0, 2), 1),
    (22, 45, 39, (1, 0, 5), 1),
)


def ghost(a):
    w = [0]
    for i in range(1, 5):
        w.append(Fraction(i*a[i]-sum(a[i-j]*w[j] for j in range(1, i)), a[0]))
    x, y, z = [w[i]-(-1)**(i-1)*w[1] for i in range(2, 5)]
    return x, y, x+4*y+2*z


def core(q):
    k = (q-1)//2
    return ghost([comb(k, i)+comb(k+1, i) for i in range(1, 6)])


def exact():
    # Both sides have degree at most 8 after multiplication by q^4.
    for n in range(1, 18, 2):
        q = Fraction(n)
        x, y, j = core(n)
        assert 48*x == q**2+2-3/q**2
        assert 64*y == -2*q**2+q-4-2/q+6/q**2+1/q**3
        assert 5760*j == -q**4-160*q**2-394+600/q**2-45/q**4
    assert ghost([1, 0, 1, -1, 1]) == (2, -3, -6)
    print("Three Laurent identities verified at nine inputs and K checked.")


def raw(a):
    # Use the original binomial coefficients on a positive odd representative.
    q = a % 343
    if q % 2 == 0:
        q += 343
    return tuple(v.numerator*pow(v.denominator, -1, 343) % 343 for v in core(q))


def det(U, V, W):
    _, a, b = U
    _, c, d = V
    _, e, f = W
    return ((c-a)*(f-b)-(d-b)*(e-a)) % 7


def table():
    rows = {}
    slopes = {}
    for a, expected in zip(A, EXPECTED):
        x, y, j = raw(a)
        curves = [raw(a*(1+7*t)) for t in range(7)]
        assert all((z-j) % 49 == 0 for _, _, z in curves)
        u, v = (curves[1][0]-x)//7 % 7, (curves[1][1]-y)//7 % 7
        col = (1, u, v)
        beta = ((curves[2][2]-2*curves[1][2]+j)//49 * 4) % 7
        alpha = ((curves[1][2]-j)//49-beta) % 7
        for t, (xx, yy, jj) in enumerate(curves):
            assert (xx-x-7*u*t) % 49 == 0
            assert (yy-y-7*v*t) % 49 == 0
            assert (jj-j-49*(alpha*t+beta*t*t)) % 343 == 0
        assert (x % 49, y % 49, j % 49, col, beta) == expected
        rows[a] = (a % 7, x % 7, y % 7, j % 49)
        slopes[a] = col
        print("donor", a, "row", *expected)
    assert all(det(*triple) for triple in combinations(set(slopes.values()), 3))
    for s in range(7):
        assert {sum(v*v for v in t) % 7 for t in product(range(7), repeat=4)
                if len(set(t)) > 1 and sum(t) % 7 == s} == set(range(7))
    print("Three-column independence and four-variable nonsingular lifts checked.")
    return rows, slopes


def plus(u, v):
    return u[0]*v[0] % 7, (u[1]+v[1]) % 7, (u[2]+v[2]) % 7, (u[3]+v[3]) % 49


def times(x, n):
    return pow(x[0], n, 7), x[1]*n % 7, x[2]*n % 7, x[3]*n % 49


def cover(rows, slopes):
    # Seed by four copies of a and one each of b,c. This takes no account
    # of the two-count proof and checks projected coverage independently.
    seeds = {plus(times(rows[a], 4), plus(rows[b], rows[c]))
             for a in (1, 3, -3) for b, c in combinations(A, 2)
             if det(slopes[a], slopes[b], slopes[c])}
    print("Distinct good projected seeds", len(seeds))
    S = seeds
    for r in range(7, 85):
        S = {plus(s, t) for s in S for t in rows.values()}
        if r in LENGTHS:
            m = LENGTHS.index(r)
            K = (1, 2, -3, -6)
            U = {plus(s, times(K, 5*l)) for l in range(m+1) for s in S}
            assert len(U) == 6*7*7*49 and 4+5*m <= r
            print("upper", "r", r, "m", m, "ordinary", len(S), "corrected", len(U))


def lower(r, m, target, slopes):
    # Eliminate tuples by projection, then check the remaining mod-49
    # fibers using all signed counts and all possible derivative changes.
    H, X, Y, J = target
    rows = {a: raw(a) for a in A}
    seen = set()
    for l in range(m+1):
        for b in range(r+1):
            for d in range(r+1-b):
                if (d+10*l-X) % 7 or (37*b+39*d-30*l-J) % 49:
                    continue
                if H % 7 not in {pow(2, b, 7)*pow(3, d, 7)*s % 7 for s in (-1, 1)}:
                    continue
                a = r-b-d
                for i, t, v in product(range(a+1), range(b+1), range(d+1)):
                    counts = (i, a-i, t, b-t, v, d-v)
                    h, x, y = 1, 10*l, -15*l
                    columns = set()
                    for q, n in zip(A, counts):
                        h = h*pow(q, n, 49) % 49
                        x = (x+n*rows[q][0]) % 49
                        y = (y+n*rows[q][1]) % 49
                        if n:
                            columns.add(slopes[q])
                    if (h-H) % 7 or (x-X) % 7 or (y-Y) % 7:
                        continue
                    seen.add((h, x, y, tuple(sorted(columns))))
    assert seen
    for h, x, y, cols in seen:
        for moves in product(range(7), repeat=len(cols)):
            dh, dx, dy = [sum(t*w for t, w in zip(moves, row)) for row in zip(*cols)]
            lifted = ((h*(1+7*dh)) % 49, (x+7*dx) % 49, (y+7*dy) % 49)
            assert lifted != target[:3]
    print("lower", "r", r, "m", m, "distinct base fibers", len(seen), "miss", target)


def main():
    exact()
    rows, slopes = table()
    cover(rows, slopes)
    lower(83, 0, (3, 0, 14, 28), slopes)
    for m in range(1, 10):
        lower(82-3*m, m, (1, 0, 7, 26), slopes)
    lower(53, 9, (1, 0, 7, 26), slopes)


if __name__ == "__main__":
    main()
