"""Rational one-sided bounds for the semiprime transition. No packages required."""
from fractions import Fraction as F

SCALE = 10**16
CELLS = 2048


def log_lower(q):
    # The calls below have 1 <= q <= 5. For z=(q-1)/(q+1), retain
    # the terms of 2 atanh(z) through z^99. Round each term downward.
    assert 1 <= q <= 5
    a, b = q.numerator - q.denominator, q.numerator + q.denominator
    n, d = a, b
    acc = 0
    for j in range(1, 100, 2):
        acc += (2*SCALE*n)//(d*j)
        n, d = n*a*a, d*b*b
    return F(acc, SCALE)


def log_upper(q):
    # 50 units cover downward rounding, one more covers the tail.
    return log_lower(q) + F(51, SCALE)


def check():
    z = F(2, 3)
    assert 2*z**101 / (101*(1-z*z)) < F(1, SCALE)
    assert log_upper(F(3)) < F(4, 3)
    r, m, h = F(1, 6), F(364, 437), F(436, 437)
    assert r > h-m and h-r < m and 2*m > h

    def a_upper(c):
        return m*log_upper(c/r) - (1-m)*log_lower((1-r)/(1-c))

    def b_upper(v):
        c, w = 1/(1+v), 1-r*v
        assert r <= c <= w <= F(1, 2)
        assert m-h+1/v > 0
        return (a_upper(c) + (m-h+1/v)*log_upper(w/c)
                - (h-m)*log_lower((1-c)/(1-w)))

    lower = log_lower(F(5))
    penalty = a_upper(m)
    step = F(2, CELLS)
    for i in range(CELLS):
        x = 3+i*step
        y = x+step
        # L integrand is an increasing factor times a decreasing one.
        lower += step*log_lower(x-2)/(x-1)*log_lower(5/y)
        # B decreases by the nested admissible regions in the note.
        top = step*log_upper(y-2)/(y-1)*b_upper(x)
        # Round up per cell to avoid large common denominators.
        penalty += F(-((-top*SCALE)//1), SCALE)
        lower = F((lower*SCALE)//1, SCALE)
    margin = (2*m-h)*lower - penalty
    assert margin > F(1, 4000)
    print("Lower bound on L in millionths", (lower*10**6)//1)
    print("Upper bound on J in millionths", -((-penalty*10**6)//1))
    print("Lower bound on margin in millionths", (margin*10**6)//1)


if __name__ == "__main__":
    check()
