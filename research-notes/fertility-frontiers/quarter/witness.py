"""Exact certificate for Section 7. No floating point or probable-prime tests."""

from fractions import Fraction
from math import factorial, isqrt, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

k = 170152520082498140521315548987960165637
p = k * 2**128 + 1
assert k % 2 and 2**127 < k < 2**128
assert 2**255 < p < 2**256
assert pow(3, (p - 1) // 2, p) == p - 1
print("Proth prime", p)

a = [q for q in range(11, 90) if all(q % d for d in range(2, isqrt(q) + 1))]
r = len(a)
assert r == 20
A = prod(a)
D = sum((A // q) * ((q * q + 6 * q + 1) // 4) for q in a)
budget = 511553347248420924347078993529956472046697978
assert p == D + A * budget
N = 2**141
assert p >= 2 * D + 4 * A and max(a) < N and 8 * r * A * N <= p
assert budget - 3 * r * N >= 2
print("A", A, "D", D, "padding budget", budget)

assert (2**71) ** 2 == 2 * N and 2 * N + 1 < 2**143
m = 2 * N // 3
assert m <= 2**141
assert 2 * N - 143 - 142 * 2**71 - 2 * (m + 141) > N // 4
B = N // (4 * 142)
assert B**r > 2**2575 * factorial(r)
assert N**r == 2**2820
print("choices per index at least", B)
print("distinct entries at least 2^2575, each at least 2^2820")

# log 2 = 2*atanh(1/3), bound the denominators of all tail terms by 3 below.
lo = Fraction(2, 3)
hi = lo + Fraction(2, 3) * Fraction(1, 27) / (1 - Fraction(1, 9))
assert hi < Fraction(7, 10)
# e = sum 1/j!, geometric majorant for the tail from j=4 onward.
assert sum(Fraction(1, factorial(j)) for j in range(4)) + Fraction(
    5, 4 * 24
) < Fraction(11, 4)
assert 255 * lo > Fraction(11, 4) ** 5
assert (256 * Fraction(7, 10)) ** 2 / 20 < 2575 * lo
print("both exceed exp(R(p)/4)")
