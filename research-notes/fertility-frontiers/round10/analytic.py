"""Exact rational checks of the exponents in analytic.md. Run with Python 3."""
from fractions import Fraction as Q


def classical(w):
    return min(3*w/(2-3*w),30*w/13,3*w/(1+w))


def refined(w):
    if w < Q(1,5) or w > Q(5,17):
        return classical(w)
    if w <= Q(1,4):
        t = 6/(8-5*w)
        target = 15*w/(8-5*w)
    else:
        t = (2+21*w-20*w*w)/(6+3*w)
        target = 10*w*(1+2*w)/(6+3*w)
    assert 0 < t < 1
    exponents = ((3+t)*w/(2-w), 3*w*(1-t/2)/(1-w),
                 (1+20*w)/6-t/2, 15*w/(8-5*w))
    assert max(exponents) == target <= classical(w)
    return target


def crossing(lam):
    if lam >= Q(7,15):
        return Q(2,3)-lam
    if lam >= Q(9,20):
        return Q(8,5)-3*lam
    return (6-10*lam)/(20*lam-3)


def check():
    print("lambda   w*   refined exception   plain exception   bias threshold")
    for lam in (Q(13,30), Q(11,25), Q(9,20), Q(7,15), Q(12,25), Q(1,2)):
        w = crossing(lam)
        alpha = 1/lam
        assert refined(w) == alpha*w
        bias = Q(9,13)-3*alpha/10
        print(lam, w, 1-alpha*w, 2-2*alpha/3, bias)
        for j in range(1, 2501):
            v = Q(j,5000)
            assert refined(v)-2*alpha*v <= -alpha*w if v >= w else refined(v) < alpha*v
            assert classical(v)-alpha*v <= bias
    assert 1-crossing(Q(13,30))*Q(30,13) == Q(71,221)
    assert Q(9,13)-Q(3,5) == Q(6,65)
    assert Q(52,105)*Q(53,105) == Q(2756,11025)
    print("Endpoint rows are limiting exponents. Mesh checks are diagnostics only.")


if __name__ == "__main__":
    check()
