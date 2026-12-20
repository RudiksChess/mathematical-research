"""Rational one-sided bounds for the semiprime transition. No packages required."""
from fractions import Fraction as F

SCALE = 10**16
CELLS = 16384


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


def check(alpha):
    beta = (1+alpha)/2
    D = (5-7*alpha)/8
    m, h = (1-beta)/D, beta/D
    assert D/6>alpha
    assert 6*m-h==4
    assert alpha<F(5,55)

    z = F(2, 3)
    assert 2*z**101 / (101*(1-z*z)) < F(1, SCALE)
    assert log_upper(F(3)) < F(4, 3)
    r = F(1,6)
    assert r > h-m and h-r < m and 2*m > h

    def a_upper(c):
        return m*log_upper(c/r) - (1-m)*log_lower((1-r)/(1-c))

    def a_lower(c):
        return m*log_lower(c/r) - (1-m)*log_upper((1-r)/(1-c))

    def b_lower(v):
        c, w = 1/(1+v), 1-r*v
        return (a_lower(c) + (m-h+1/v)*log_lower(w/c)
                - (h-m)*log_upper((1-c)/(1-w)))

    def b_upper(v):
        c, w = 1/(1+v), 1-r*v
        assert r <= c <= w <= F(1, 2)
        assert m-h+1/v > 0
        return (a_upper(c) + (m-h+1/v)*log_upper(w/c)
                - (h-m)*log_lower((1-c)/(1-w)))

    lower = log_lower(F(5))
    upper = log_upper(F(5))
    rebate = a_lower(m)
    penalty = a_upper(m)
    step = F(2, CELLS)
    for i in range(CELLS):
        x = 3+i*step
        y = x+step
        # L integrand is an increasing factor times a decreasing one.
        lower += step*log_lower(x-2)/(x-1)*log_lower(5/y)
        upper += step*log_upper(y-2)/(y-1)*log_upper(5/x)
        upper = F(-((-upper*SCALE)//1), SCALE)
        rebate += step*log_lower(x-2)/(x-1)*b_lower(y)
        rebate = F((rebate*SCALE)//1, SCALE)
        # B decreases by the nested admissible regions in the note.
        top = step*log_upper(y-2)/(y-1)*b_upper(x)
        # Round up per cell to avoid large common denominators.
        penalty += F(-((-top*SCALE)//1), SCALE)
        lower = F((lower*SCALE)//1, SCALE)
    low, high = (2*m-h)*lower - penalty, (2*m-h)*upper - rebate
    assert low<=high
    print("alpha",alpha,"margin in millionths",low*10**6//1,-((-high*10**6)//1))
    return low,high

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    assert check(F(901,10000))[0] > F(1,50000)
    assert check(F(2253,25000))[1] < -F(1,50000)
