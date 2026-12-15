# How many seed residues can a small hare tree encode?

This is a partial obstruction for extremal prime rows. The bound counts
local prime factors and their possible binary-cut residues jointly.
It does not require a uniform bound for the number of residues at each
prime. All logarithms are natural.

Call a nonconstant vertex of a positive hare tree **spare** when fewer
than all maximum slots are needed in its canonical split. In the notation
of the [upper bound](../round8/upper.md), its type $(a,r)$ is one of
$(1,1),(2,1),(2,2)$. Let $s(V)$ count all spare vertices in the tree
of $V$, including its root when spare. Every word here has multiplicities
at most two. Write $D=D_H$, and put
$$
 \mathcal R(V)=(H(V),D(V)\bmod H(V)).
$$

**Inventory bound.** Consider unordered collections of $m\ge1$ records
from words $V_i$ with positive hare counts, spare roots, and distinct
first coordinates. Assume
$$
 \sum_i\delta(V_i)\ge0,\qquad
 \prod_i H(V_i)\le P,\qquad \sum_i s(V_i)\le S.
$$
For every real $\sigma>1$ the number of collections is at most
$$
 \frac{P^\sigma}{m!}
 \sum_{j=m}^S(48\zeta(\sigma))^j. \tag{1}
$$
Here $\zeta(\sigma)=\sum_{n\ge1}n^{-\sigma}$. No primality assumption
enters (1).

In particular, for $m=1$ and $S=o(\log P)$ there are at most
$P^{1+o(1)}$ records, summed over all first coordinates. For example,
in $[P/2,P]$ the number of primes having more than $P^\eta$ accessible
offsets under this complexity bound is $O(P^{1-\eta+o(1)})$ for any
fixed $\eta>0$. To see this, first use (1) with fixed $\sigma>1$,
then let $\sigma$ decrease to one. For $S\le (\log P)/24$ there
are at most $P^{3/2+o(1)}$ records by taking $\sigma=5/4$ and using
$\zeta(5/4)\le5$.

## Compressing full vertices

Let $F_V=G_V^H/z$, $z=(1-u)^{-1}$ and $K=1+u^2z$.
Use the five local formulas of [Section 1](../round8/upper.md).
The two full types multiply their children's $F$ series and add
a prefactor $z$ or $1+uz^2=zK$. A constant leaf contributes $z$
or $z^2$.

Retain only spare vertices, joining each to its nearest spare
descendants in left-to-right order. For a retained vertex $V$ with
retained children $V_1,\ldots,V_d$, the product of the $F$ series
of its **original** children is exactly
$$
 B_V=z^{w_V}K^{j_V}\prod_{i=1}^d F_{V_i}.
$$
Here $w_V$ is the number of suppressed full vertices between the vertex
and its retained children, plus the lengths of the constant leaves in
the same region. The number $j_V$ counts the suppressed full vertices
of type $(2,3)$ there. In particular both are nonnegative integers.
The retained vertex type and this product determine its entire series,
since the $(2,2)$ formula depends on the product alone. Both $H(V)$
and $D(V)$ are recoverable from the series.

At all three spare types, the constant term is $[u](z B_V)$ or
$[u^2](z B_V)$. The latter is at least the former. Nonnegativity yields
$$
 H(V)\ge(1+w_V)\prod_{i=1}^d H(V_i).
$$
Consequently over the forest we have
$\prod_V(1+w_V)\le P$. The balance of an original nonconstant vertex
is the sum of child balances plus $2-r$. The leaves have balance zero.
The only negative increments are exactly the vertices counted by the
$j_V$'s. Hence $\sum_V j_V\le\sum_i s(V_i)$.

With $j$ retained vertices, at most $4^j$ ordered forests are possible
by encoding each vertex with an opening and a closing parenthesis.
There are at most $3^j$ type lists and $\binom{2j}j\le4^j$ possible
lists of corrections $j_V$ by stars and bars. The number of lists of
$w_V$ satisfying the product bound is at most
$$
 P^\sigma\sum_{w_1,\ldots,w_j\ge0}\prod_i(1+w_i)^{-\sigma}
 =P^\sigma\zeta(\sigma)^j.
$$
These codes determine the ordered record lists. Each admissible
unordered collection has all $m!$ distinct orderings, proving (1).

## Conditional sparsity of near equality

Consider a family of primes $p\to\infty$ whose rows contain witnesses
with $\log T=(1/4+o(1))(\log p)^2/\log\log p$. Use the reduced
word $W$ of the [prime-row upper proof](../round8/upper.md).
The [stability argument](../round8/stability.md) supplies many small
spare nodes on the frontier. For clarity, here is why one can retain
only nodes with **no strict spare ancestor**.

The stability proof bounds by $p^{1/4+o(1)}$ the total unit length
charged to each large spare vertex. There are $p^{o(1)}$ large spares
and the stopped small spares have total length $p^{o(1)}$. Within
a large spare subtree every stopped unit is charged to a real spare.
The number of branching nodes is at most the number of leaves,
and all unary nodes of the truncated subtree are large spares.
Thus each such subtree has length at most $p^{1/4+o(1)}$.
Stop instead at the first spare or unit. If there are $d$ stopped
spares, then $\delta(W)\le\sum_V\delta(V)$ over these $d$ nodes.
The interval lemma locates at least $\sum_V(\delta(V)-1)$ lifts
inside their disjoint intervals. Hence at most $d$ lifts have length
over $p^{3/8}$. Stability requires $(1+o(1))m_0$ such lifts, where
$m_0=(\log p)/(2\log\log p)$. Since only $o(m_0)$ first spares are
large and the old frontier had $(1+o(1))m_0$ small spares, all but
$o(m_0)$ of the old small spares have no strict spare ancestor.

Take the subset of these first small spares that are prime and have
the adjacency property of stability. Write these $m\sim m_0$ words
as $V_i=Y_iv_i$, with $T(Y_i)>0$. They have positive balance,
since $\delta(Y_i)\ge0$ and the last step is a strict ascent.
Write $A=H(W)=p^{1/2+o(1)}$ and $a_i=H(V_i)$.
The two full formulas imply that counts multiply and the ratio
$D/H$ adds up to an integer correction. More precisely the correction
is zero at $(1,2)$ and minus one at $(2,3)$. Isolating any single
first spare and following its path up to the root therefore gives
$$
 a_i\mid A,\qquad p\equiv D(W)\equiv(A/a_i)D(V_i)\pmod{a_i}.
 \tag{2}
$$
Every sibling term in this expansion has factor $a_i$, since all
siblings have integer binary counts. In the two reductions $D(W)$
is either $p$ or $p+A$. Since $p$ is prime and $A<p$, each $a_i$
divides $A$ exactly once. In particular the $a_i$ are distinct.
Put $P_0=\prod_i a_i$. Their size estimates give
$P_0=p^{1/2+o(1)}$: for every fixed $\epsilon>0$ all but $o(m)$
of them are at least $(\log p)^{1-\epsilon}$, and $P_0\le A$.

Suppose one can choose such witnesses with
$\sum_i s(V_i)\le c\log p$ for a fixed $c\ge0$.
For $X\le p\le2X$, take $\sigma=5/4$ in (1), using
$P=X^{1/2+o(1)}$ and $m!=X^{1/2+o(1)}$ by Stirling. There are at
most $X^{1/8+c\log 240+o(1)}$ unordered record lists.
The residual factor $A/P_0$ has $X^{o(1)}$ choices.
Given the records and this factor, (2) fixes the class modulo $P_0$
by CRT. Each class has at most $X^{1/2+o(1)}$ representatives.
The number of possible values of $m$ is $X^{o(1)}$ as well.
Thus the number of primes in this dyadic interval in the family is
at most
$$
 X^{5/8+c\log 240+o(1)}. \tag{3}
$$
For $c=1/20$ the exponent is less than $0.9$. If instead
$\sum_i s(V_i)=o(\log p)$, letting $\sigma$ decrease to one in
(1) improves (3) to $X^{1/2+o(1)}$. This includes the elementary
seeds of the [common construction](../round8/construction.md),
whose shared wrappers add only full nodes. These upper bounds
concern witnesses attaining the extremal scale, not arbitrary
members of those rows.

Equivalently, a family of near equality with $X^{1-o(1)}$ primes on
a sequence of dyadic intervals would need witnesses with a positive
fraction of the available $\log p$ spare vertices inside the selected
seeds, apart from a power-saving exceptional set. This proof does
not exclude that possibility and does not resolve the unrestricted
prime limsup.

## Even three spares need not give a bounded number of residues

For each fixed positive integer $J$, almost every prime $q$ admits
at least $J$ distinct nonzero offsets from seeds with just three
spare vertices and positive tortoise count before the last lift.
Here the exceptional set is $o(\pi(x))$ as $x\to\infty$ for each fixed
$J$. This is consistent with (1).

Take a prime $b\ge11$ and use its unwrapped seed from
[the common construction](../round8/construction.md). Its common weak
series has coefficients $b,D,E$ in degrees zero through two, where
$4D=b^2+6b+1$. There are just two spares, the two fresh lifts,
since all shifts used in constructing the seed are full joins.
Whenever $b\mid4q-1$ and $q$ is sufficiently large for this fixed $b$,
$s=(q-D)/b$ is integral and at least two. Shift by $z^s$ and append
one more fresh maximum. The resulting prime count is $q$, the truncation
has tortoise count $b$, and the binary sum is
$$
 q+E+sD+bs(s+1)/2
 =q^2/(2b)+3q/2+K_b,\qquad
 K_b=E-D(D+b)/(2b).
$$
This is the first nontrivial level of the [recursive
construction](recursive.md). The rational $K_b$ has exact denominator
$b$, because $D(D+b)$ is even and $D$ is coprime to $b$.
Thus for a fixed finite list of distinct $b$ these rational numbers
are distinct and nonzero, and remain so modulo every sufficiently
large prime $q$. The offsets are precisely those reductions.

Choose a finite set of these auxiliary primes with $\sum_b1/(b-1)$
arbitrarily large. By the fixed-modulus prime number theorem in
arithmetic progressions used in the common construction and CRT, the
limiting distribution of the number of successes $b\mid4q-1$
among primes $q$ is that of a sum of independent Bernoulli variables
with probabilities $1/(b-1)$. Its variance is at most its mean.
Chebyshev's inequality bounds the upper relative density of fewer
than $J$ successes by an arbitrarily small constant, proving the claim.

## Checks

Run `python3 -B seeds.py` alongside the previous round. The script
tests 18,355 positive words of lengths one through eight, reconstructing
four coefficients from the compressed trees of all 4,589 spare-rooted
words. It also checks the product bound and exact balance accounting.
See [the output](seeds.txt). The asymptotic deductions remain written
proofs for independent review.
