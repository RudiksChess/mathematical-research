"""Exact coefficient certificate for local.md. Python 3.9+, no packages."""
from fractions import Fraction as Q
from itertools import product
from math import comb

ZERO = (0, 0, 0, 0)


class Poly(dict):
    """Sparse Laurent polynomials in x, L, q, w over the rationals."""
    def __add__(self, other):
        p = Poly(self)
        for key, a in poly(other).items():
            p[key] = p.get(key, 0) + a
            if not p[key]:
                del p[key]
        return p

    __radd__ = __add__

    def __neg__(self):
        return Poly({key: -a for key, a in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        p = Poly()
        other = poly(other)
        for u, a in self.items():
            for v, b in other.items():
                key = tuple(i+j for i, j in zip(u, v))
                p[key] = p.get(key, 0) + a*b
                if not p[key]:
                    del p[key]
        return p

    __rmul__ = __mul__

    def __truediv__(self, other):
        [(v, b)] = poly(other).items()
        return self * Poly({tuple(-j for j in v): 1/b})

    def __pow__(self, n):
        p = poly(1)
        for _ in range(n):
            p = p*self
        return p

    def translate(self, *shifts):
        """Substitute variable = new variable + shift."""
        p = self
        for idx, h in enumerate(shifts):
            out = Poly()
            for u, a in p.items():
                n = u[idx]
                assert n >= 0
                for j in range(n+1):
                    key = u[:idx]+(j,)+u[idx+1:]
                    out[key] = out.get(key, 0) + a*comb(n, j)*h**(n-j)
            p = Poly({u: a for u, a in out.items() if a})
        return p

    def positive(self, *shifts):
        p = self.translate(*shifts)
        assert p.get(ZERO, 0) > 0 and min(p.values()) > 0
        return len(p)


def poly(a):
    return a if isinstance(a, Poly) else Poly({ZERO: Q(a)} if a else {})


X, L, q, w = [Poly({u: Q(1)}) for u in product(range(2), repeat=4) if sum(u) == 1][::-1]


def terms(x, g, d, i, k, T):
    h = x + g
    A = x*g + x**2/2 + k + d
    F = (h**3-g**3)/6 + (k+d)*h + (i-Q(1, 24))*x
    M = (h**4-g**4)/24 + (k+d)*h**2/2 + T*h + d*k + Q(d, 12) + (i-Q(1, 24))*A
    return A, F, M


def check(d, e, i, j):
    x = X
    g = (L*x+d-e)/q + L + q/2
    k = x**2*w/2
    T = k*x*(w-1)/3
    A, F, M = terms(x, g, d, i, k, T)
    B, G, U = terms(x+q, g-q-L, e, j, k, T)
    assert A == B
    slope = 24*q*(A*L-F+G)
    r = d-e
    assert slope == (12*L**2*x*(x+q)-12*r*r-12*r*q*(q+2*x)
                     -24*i*q*x+24*j*q*(x+q)+q**4-q**2)
    R = 576*q**3*(2*A*(M-U)-(F-G)*(F+G+2*T))
    size = R.positive(Q(5, 2), 2, 1, 0)
    # L = 1. X now stands for t' and w for k.
    gp = X + Q(3, 2)
    x = q*(q/2+gp) + e-d
    A, F, _ = terms(x, gp+q+1, d, i, w, 0)
    B, G, _ = terms(x+q, gp, e, j, w, 0)
    assert A == B
    delta = F-G
    delta.positive(j, 0, 1, 0)
    gap = A-delta
    assert all(u[3] == 0 for u in gap)
    gap.positive(j, 0, 6)
    gap.positive(8, 0, 1)
    for n in range(1, 6):
        for t in range(j, 8):
            if t == 1 and not j:
                continue
            if x.translate(t, 0, n).get(ZERO, 0) < Q(5, 2)+d:
                continue
            value = gap.translate(t, 0, n).get(ZERO, 0)
            if value <= 0:
                exceptions.append((d, e, i, j, n, t, value))
    return size


def lift(P, s, d):
    return [v for a in P for v in [*range(2, a+s+1), a+s+1+d]]


def moments(P):
    mu = Q(sum(P), len(P))
    y = [v-mu for v in P]
    return (mu, sum(v**2 for v in y)/(2*len(P)), sum(v**3 for v in y)/(6*len(P)),
            sum(v**4 for v in y)/(24*len(P)))


def direct():
    cases = 0
    for b in range(2, 9):
        for mode in range(min(2, b-1)):
            base = lift([0], b, mode)
            for P in [base, lift(base, 0, 0), lift(base, 1, 1)]:
                mu, k, T, W = moments(P)
                for (s, d), (t, i) in product([(0, 0), (1, 1), (2, 0), (3, 1)], repeat=2):
                    out = lift(lift(P, s, d), t, i)
                    A, F, M = terms(mu+s, t+Q(3, 2), d, i, k, T)
                    mean, var2, _, _ = moments(out)
                    assert len(out) == A*len(P)
                    assert mean == Q(3, 2)+(F+T)/A
                    assert 2*var2 == 2*(M+W)/A-((F+T)/A)**2-Q(1, 12)
                    cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    exceptions = []
    print("Direct moment tests:", direct())
    print("Positive translated coefficients in 16 polynomials:",
          sum(check(*m) for m in product(range(2), repeat=4)))
    assert exceptions == [(1, 0, 1, 0, 2, 0, -3), (1, 0, 1, 0, 3, 0, -2)]
    print("Exceptional L=1 tuples (d,e,i,j,q,t',A-delta):", exceptions)
