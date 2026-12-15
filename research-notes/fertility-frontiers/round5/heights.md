# Finite prime rows grow faster than any fixed power on almost all primes

Let $\mathcal J_p$ be the set of tortoise counts attainable with hare
count $p$ on a single double-occurrence word. The [upper bound](finite.md)
makes each prime row finite. This complementary proposed result shows
how large those finite sets must be.

**Theorem.** For each fixed real $C>0$, the proportion of primes
$p\le X$ for which $|\mathcal J_p|\ge p^C$ tends to one. Furthermore
there are infinitely many primes satisfying
$$
 \log|\mathcal J_p|\gg\frac{(\log p)^2}{\log\log p}.
$$
The same lower bounds then hold for the largest element, up to a
subtraction of one. The size lower bounds count distinct integer
values, not distinct words for a given pair.

## 1. An independent choice in every factor

Fix distinct primes $a_1,\ldots,a_r$ congruent to one modulo four.
Write $A=\prod a_i$ and
$$
 D=\sum_i \frac{A}{a_i}\,D_{a_i},\qquad
 D_a=(a^2+6a+1)/4 .
$$
The starting words $W_a$ of [the rectangle construction](rectangle.md)
have both counts $a$ and both binary cut sums $D_a$. Deleting the
terminal maximum leaves tortoise count two and binary sum $a$.
Apply $k_i\ge0$ shared wraps to $W_{a_i}$. Each wrap adds twice the
hare count to the hare binary sum. On the truncation it adds twice
the tortoise count to the tortoise binary sum. Lifting the truncation
recovers the current word. Thus the three data after wrapping are
$$
 (H,D_H,T)=(a_i,D_{a_i}+2a_i k_i,a_i+4k_i).
$$
Join these words one by one by placing the left alphabet strictly
above the right and appending a fresh maximum. Each join multiplies
the two cut series separately. Join one final tight block of length
$c-1$ for any $c\ge2$. The resulting word $U$ has
$$
 D_H(U)=D+A(2\sum_i k_i+c),\qquad T(U)=\prod_i(a_i+4k_i).
$$
Completing the singletons as in Section 2 of the rectangle proof gives
this pair in the joint spectrum. All constructions respect multiplicity
at most two before completion.

In particular, if $p\equiv D\bmod A$ and $p$ is large compared to the
tuple, choose each $q_i=a_i+4k_i$ independently among primes congruent
to one modulo four in $[Y,2Y]$, with $Y=p/(8Ar)$. For $Y>\max a_i$
the $k_i$ are nonnegative and $2\sum k_i\le rY=p/(8A)$, so
$c=(p-D)/A-2\sum k_i\ge2$ once $p\ge2D+4A$.
If $M$ primes are available, unique factorization gives exactly
$\binom{M+r-1}r\ge M^r/r!$ different products. The
[prime number theorem in arithmetic progressions](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf#page=1)
at modulus four gives $M\gg Y/\log Y$. For a fixed tuple this yields
$\gg_{a_1,\ldots,a_r}(p/\log p)^r$ distinct elements.

## 2. Almost every prime admits a suitable fixed tuple

The congruence for a tuple is reduced, since
$4D\equiv A/a_i\not\equiv0\bmod a_i$ for each $i$.
Start with the empty tuple, $A=1,D=0$. Suppose we already restrict
$p$ to $p\equiv D\bmod A$. Extend the tuple by any prime
$a\equiv1\bmod 4A$. Then $A'=aA$ and $D'=aD+AD_a$.
The old residue modulo $A$ is unchanged. The sole new requirement is
$4p\equiv A\bmod a$, a nonzero residue.

Among primes in the old class, the relative density missing every
extension from a finite set $E$ of such primes is
$\prod_{a\in E}(1-1/(a-1))$, by CRT and the prime number theorem
for the fixed product modulus. The reciprocal sum over the eligible
primes diverges by the same theorem and partial summation. Hence
a finite collection of children misses an arbitrarily small proportion.

For fixed depth $r$ and $\epsilon>0$ build a finite tree. At each
level divide an absolute loss budget $\epsilon/r$ among the finitely
many parents and choose their children accordingly. The union bound
allows the classes to overlap. The final finite list covers a lower
relative density at least $1-\epsilon$ among primes. Choose $r>C$.
Beyond the largest threshold of these finitely many tuples every
covered prime has at least $p^C$ values by Section 1. Letting
$\epsilon$ tend to zero proves the first assertion.

## 3. A large subsequence

Take the first $r$ primes congruent to one modulo four. Then
$\log A\asymp r\log r$, $\max a_i=O(r\log r)$ and
$D/A=O(r^2\log r)$. Apply [Linnik's least-prime theorem](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1)
to the reduced class $A^2+(D\bmod A)$ modulo $A^3$.
There is a prime in it with $A^2\le p\le A^{O(1)}$.
Now $p\ge2D+4A$ for large $r$ and $Y\ge\sqrt p/(8r)$, so
$\log M\gg\log p$. Consequently
$$
 \log|\mathcal J_p|\ge r\log M-\log(r!)\gg r\log p
 \gg(\log p)^2/\log\log p .
$$
The primes are unbounded with $r$. This argument does not give that
rate for a density-one set.

## Checks

[The program](heights.py) varies prime factors independently subject
to a fixed budget, constructs every indicated target and evaluates
both maps by inverse recursion. Its [table](heights.tsv) gives
lower bounds on row sizes for three illustrative primes. No assertion
of exhaustive enumeration is made there.
