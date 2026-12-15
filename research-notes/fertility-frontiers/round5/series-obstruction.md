# The joint spectrum detects primality

This deduction depends on the proposed [finite-row theorem](finite.md).
It concerns the **set of attainable pairs**, counted once each.
A series that counts words by length or keeps multiplicities of witnesses
is a different object.

Write $\mathcal J_n$ for the row of tortoise counts at hare count $n$.
Assume each prime row is finite and each composite row is cofinite.
Then the joint spectrum is not semilinear and its indicator series
$$
 F(x,y)=\sum_{n\ge2}\sum_{t\in\mathcal J_n} x^ny^t
$$
is not D-finite over $\mathbb Q$. In fact there is no nonzero linear
differential equation in $x$ alone with coefficients in $\mathbb Q[x,y]$.

## Semilinearity

Suppose the spectrum were a finite union of translates of finitely
generated submonoids of $\mathbb N^2$. A translated monoid has an
infinite row exactly when it has a generator $(0,b)$ with $b>0$
and the first coordinate is in its projection. Indeed all coefficients
of generators with positive first coordinate are bounded on a fixed
row. Each such projection is ultimately periodic. If it contains a
positive step, use the least element in each represented residue
modulo that step. If it has no positive step, it is a singleton.
Hence the set of infinite rows is ultimately periodic, which would
make the primes ultimately periodic. This is impossible since there
are infinitely many primes and arbitrarily long blocks of composites.
By the [Presburger characterization of semilinear sets](https://leanprover-community.github.io/mathlib4_docs/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.html)
the spectrum is also not definable in Presburger arithmetic.

## A specialization that records the primes

Let $B=(1-y)F$. Every coefficient $B_n(y)=[x^n]B$ is a polynomial,
since each row is either finite or cofinite. For $n\ge2$ the value
$B_n(1)$ is zero for primes and one for composites. The specialization
here is coefficientwise in $x$ **after** multiplication by $1-y$.

A linear differential equation for $F$ in $x$ holds also for $B$.
Divide the coefficients by their largest common power of $1-y$,
which is permissible over the integral domain $\mathbb Q[y][[x]]$.
Evaluation at one now gives a nontrivial differential equation with
polynomial coefficients for $\sum_{n\ge2}B_n(1)x^n$. Its coefficients
therefore satisfy a nontrivial recurrence with polynomial coefficients
for all sufficiently large $n$. Indeed each operator term
$x^i\partial_x^j$ contributes a shift $j-i$ with a falling factorial
of degree $j$, and different terms at the same shift have distinct degrees.

Write the recurrence in forward form
$\sum_{i=0}^d P_i(n)B_{n+i}(1)=0$ with $P_d$ nonzero. Long runs of
composites imply $\sum_i P_i(n)=0$ for infinitely many $n$, hence the
sum vanishes identically. It follows that the prime indicator
$1-B_n(1)$ satisfies the same recurrence eventually. Beyond all roots
of $P_d$, any run of $d$ zero entries forces all subsequent entries
to vanish. The case $d=0$ forces eventual vanishing directly.
But for each $k$ the integers $k!+2,\ldots,k!+k$ are composite, and
there are primes arbitrarily far beyond them. This contradiction
proves the assertion. It rules out a rational generating function
in particular.
