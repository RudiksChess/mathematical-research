"""Check the four derivative rows, all initial lifts and selected exact products."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

if not __debug__:
    raise SystemExit("Assertions required")


def binomial(x, k):
    y = F(1)
    for i in range(k):
        y *= (x-i)/(i+1)
    return y


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def ghost(p, m=None):
    w = [0]
    for i in range(1, 5):
        t = i*p[i]-sum(p[i-k]*w[k] for k in range(1, i))
        w.append(t*pow(p[0], -1, m) % m if m else t/p[0])
    return w[1], w[2]+w[1], w[3]-w[1], w[4]+w[1]


def h(q):
    assert q % 5
    return (q**4-1)//5


def core(q):
    n = F(q-1, 2)
    p = [binomial(n, i)+binomial(n+1, i) for i in range(1, 6)]
    _, a, b, c = ghost(p)
    return a, b, c-h(q)-4*a-3*b


def row(q):
    a, b, g = core(q)
    slopes = tuple(mod((y-x)/5, 5) for x, y in zip((a, b, g), core(6*q)))
    return (h(q)%5, mod(a, 25), mod(b, 25), mod(g/5, 5), *slopes)


rows = {q: row(q) for q in (1, -1, 2, 3)}
assert rows == {
    1: (0, 0, 0, 0, 1, 1, 0),
    -1: (0, 0, 0, 0, 1, 1, 0),
    2: (3, 13, 0, 0, 4, 2, 1),
    3: (1, 3, 21, 1, 4, 1, 1),
}


def typ(q):
    return {1: 1, 2: 2, 3: 3, 4: -1}[q % 5]


def vector(q):
    _, _, _, _, a, b, g = rows[typ(q)]
    return (1, a, b, (g+4*h(q)) % 5)


def solve(columns, target):
    """One solution over F_5, with an assertion of full row rank."""
    d, n = len(target), len(columns)
    matrix = [list(r)+[t] for r, t in zip(zip(*columns), target)]
    pivots = []
    for col in range(n):
        i = len(pivots)
        if i == d:
            break
        j = next((k for k in range(i, d) if matrix[k][col] % 5), None)
        if j is None:
            continue
        matrix[i], matrix[j] = matrix[j], matrix[i]
        inv = pow(matrix[i][col], -1, 5)
        matrix[i] = [x*inv % 5 for x in matrix[i]]
        for j in range(d):
            if i != j:
                t = matrix[j][col]
                matrix[j] = [(x-t*y) % 5 for x, y in zip(matrix[j], matrix[i])]
        pivots.append(col)
    assert len(pivots) == d
    answer = [0]*n
    for i, j in enumerate(pivots):
        answer[j] = matrix[i][-1]
    return answer


three = [vector(q)[:3] for q in (1, 2, 3)]
small = {r: solve(three, r) for r in product(range(5), repeat=3)}
xy = {(x*x+y*y)%5: (x, y) for x, y in product(range(5), repeat=2) if x or y}
assert len(xy) == 5


def first(H, a, b, U):
    """Construct one regular lift of an ordinary target modulo 25."""
    n3 = (b-1) % 5+1
    n2 = (2*a-n3-1) % 5+1
    if (pow(2, n2, 5)*pow(3, n3, 5)*pow(H, -1, 5)) % 5 in (2, 3):
        n2 += 5
    eps = [2]*n2+[3]*n3+[1]*(16-n2-n3)
    if prod(eps) % 5 != H % 5:
        eps[-1] = -1
    assert prod(eps) % 5 == H % 5 and n2+n3 <= 15 and U % 5 == 0
    base_a = 13*n2+3*n3
    base_b = 21*n3
    digits = ((H*pow(prod(eps), -1, 25)%25-1)//5,
              (a-base_a)//5 % 5, (b-base_b)//5 % 5)
    sums = small[digits]
    ts = [0]*16
    ts[-1], ts[0], ts[n2] = sums
    # The fourth coordinate V = U/5 + h(P)^2/2 is additive mod 5.
    want = U//5+3*h(H)**2
    now = sum(rows[q][3]+t*rows[q][6]+3*(rows[q][0]+4*t)**2
              for q, t in zip(eps, ts))
    x, y = xy[(want-now) % 5]
    for q in (1, 2, 3):
        ids = [i for i, v in enumerate(eps) if q == v and ts[i] == 0]
        if len(ids) >= 4:
            break
    assert len(ids) >= 4
    for i, t in zip(ids, (x, -x, y, -y)):
        ts[i] = t
    return [(q*(1+5*t)) % 25 for q, t in zip(eps, ts)]


def positive(q, m):
    q %= m
    while q < 9 or q % 2 == 0:
        q += m
    return q


def donor(q):
    assert q >= 9 and q % 2 == 1
    return [comb(q//2, i)+comb(q//2+1, i) for i in range(1, 6)]


def state(qs, m):
    """Recover the four ordinary coordinates by direct binomial expansion."""
    r = 5*m
    P = prod(qs) % r
    a = b = c = 0
    for q in qs:
        _, x, y, z = ghost(donor(positive(q, r)), m)
        a += x
        b += y
        c += z
    return (P % m, a % m, b % m, (c-h(P)-4*a-3*b) % m)


def all_first():
    # Independently precompute a,b,g by the binomial recursion.
    raw = {}
    for q in range(1, 25):
        if q % 5:
            raw[q] = state([q], 25)[1:]
            for t in range(1, 5):
                assert state([q+25*t], 25)[1:] == raw[q]
    count = 0
    for H, a, b, U in product(raw, range(25), range(25), range(0, 25, 5)):
        qs = first(H, a, b, U)
        assert prod(qs) % 25 == H
        A = B = V = 0
        col = set()
        for q in qs:
            x, y, g = raw[q]
            A += x
            B += y
            V += g//5+3*h(q)**2
            col.add(vector(q))
        assert (A % 25, B % 25, (5*V-15*h(H)**2) % 25) == (a, b, U)
        assert len({v[:3] for v in col}) == 3 and len(col) > 3
        count += 1
    assert count == 62500
    print("All regular initial targets", count)


def mul(p, q, m):
    return [sum(p[i]*q[j-i] for i in range(j+1)) % m for j in range(5)]


def example(p, e):
    """Solve through degree four, then multiply the original series to check."""
    m = 5**e
    H = p[0]
    w, a, b, c = ghost(p, m)
    j = ((c-h(H)-4*a-3*b)*2) % 5
    a -= 2*j
    b += 3*j
    c -= 2*j
    U = c-h(H)-4*a-3*b
    qs = first(H, a, b, U)
    for n in range(2, e+1):
        d = 5**n
        P, A, B, V = state(qs, 5*d)
        assert all(x % d == 0 for x in (H-P, a-A, b-B, U-V))
        cols = [(*vector(q)[:3], vector(q)[3]-4*h(P)) for q in qs]
        delta = ((H-P)//d * pow(P, -1, 5), (a-A)//d, (b-B)//d, (U-V)//d)
        ts = solve(cols, delta)
        qs = [q*(1+d*t) % (5*d) for q, t in zip(qs, ts)]
    Q = [positive(q, 5*m) for q in qs]
    base = [1, 0, 0, 0, 0]
    for q in Q:
        base = mul(base, donor(q), m)
    for _ in range(j):
        base = mul(base, [1, 0, 1, -1, 1], m)
    # The original z^(3r+s) includes a further z^2 in each donor.
    s = 2+(w-ghost(base, m)[0]-5*16-2) % m
    base = mul(base, [comb(5*16+s, i) for i in range(5)], m)
    assert base == p
    return j


def lower():
    assert tuple(x % 25 for x in ghost([3, 0, 10, 15, 7], 25)) == (0, 15, 15, 1)
    pairs = set()
    for n, m in product(range(4), repeat=2):
        if n+m not in (1, 3):
            continue
        for x, y, z in product(range(5), repeat=3):
            if (n+m == 3 and x) or (not n and y) or (not m and z):
                continue
            if (x+y+z) % 5 == 4:
                pairs.add(((3*(n+m)+x+4*y+4*z) % 5, (m+x+2*y+z) % 5))
    assert {x for x, y in pairs if x == y} == {0}
    assert {3-2*k for k in range(4)}.isdisjoint({0})
    print("Length 15 obstruction checked for every possible correction")


if __name__ == "__main__":
    print("Rows (h,a,b,g/5,Da,Db,Dg)", rows)
    lower()
    all_first()
    rng = Random(11917)
    for e in (1, 2, 3, 4, 5, 8, 16, 30):
        m = 5**e
        corrections = set()
        for _ in range(50):
            p = [rng.randrange(m) for i in range(5)]
            if p[0] % 5 == 0:
                p[0] += 1
            corrections.add(example(p, e))
        print("Exponent", e, "checked 50 products, corrections", sorted(corrections))
