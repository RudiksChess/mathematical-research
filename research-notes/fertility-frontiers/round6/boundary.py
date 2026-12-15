"""Direct checks of the sharp cut family and the two smallest rows."""
from collections import Counter
from check import inverse


def check(w, k, h, t):
    assert set(Counter(w).values()) == {k}
    assert inverse(w, True) == h and inverse(w, False) == t


if __name__ == "__main__":
    for k in range(2, 51):
        w = (4,) + (2, 3, 4)*(k-1) + (2,) + (1,)*k + (3,) + (5,)*k
        check(w, k, 5**(k-1), 2**(k-1))
        check((6,) + w + (6,)*(k-1), k, 0, 2**(k-1))
        check((1,)*k, k, 1, 1)
        if k <= 12:
            desc = tuple(x for x in range(k+1, 0, -1) for _ in range(k))
            check(desc + (k+2,)*k, k, 1, 0)
    print("Boundary and small-row checks passed.")
