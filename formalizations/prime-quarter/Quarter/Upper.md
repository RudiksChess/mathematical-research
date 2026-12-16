# Testing the upper quarter

## Boundary test

The one-lift loss in the interval lemma is necessary, even for a
double-occurrence target of prime hare count. Consider

$$
 W=1\,0\,1\,0\,2\,2,\qquad E=W[1:3]=0\,1.
$$

The indices are zero-based and the right endpoint is excluded. The
only positive decomposition of the prefix before the two maxima into
three hare slots is $1\mid 01\mid 0$. Indeed $10$ and $010$ end below
their maximum and $101$ has separated maxima. Thus $H(W)=2$, the
root is full, and $E$ is a spare child with $\delta(E)=1$.
For tortoise, the repeated maximum reduces the count to
$T(10102)=D_T(1010)$. The only positive binary cut is $101\mid0$,
with $T(101)=T(1)T(0)=1$. Both splits preserve the balance, and the
tree has no lift. This concrete target falsifies the stronger
“at least $\delta(E)$ lifts” statement. It does not contradict the
manuscript's $\delta(E)-1$. This is a hand calculation, independently
reproduced using the recurrences in the repository's
[finite checker](../../../research-notes/fertility-frontiers/quarter/upper.py).

I also checked the endpoint exclusion in the case where the previous
letter equals the terminal maximum. The cap of two forces the terminal
run of $E$ to have length one, making the final step an ascent. If $E$
ends in two maxima, the preceding letter must instead be strictly
greater. The interval proof relies on that distinction.

## Formal reduction

All the declarations below live under `Quarter.Upper`. There are no
distribution estimates for primes in this upper-bound argument. The
scope is the leading constant only.

* [Upper.lean](Upper.lean) defines explicit coefficient sequences and
  convolution. A `Tree` represents a truncated computation of $G^H/z$.
  Join prefactors have constant term one. A ternary product can be
  represented by two binary joins using the identity series for the
  intermediate product. The three spare modes are one fresh maximum,
  two with one block, and two with two blocks. The distinct-factor
  contribution in both doubled cases is present. For an order bound
  $a$, coefficient $j$ must be divisible by $q^{\max(0,a-j)}$.
  This covers zero coefficients. It works for any integer $q\ge2$,
  without requiring primality of $q$.
* `Tree.multiplicity` uses primality of the **root**. For a fixed $q$
  at most $2b$ stopped spares have count divisible by $q$, and at most
  one is in the first tier. Strict growth at the spare root excludes
  $q=p$. Here $b$ is the number of expanded spare nodes. The number
  $P$ is the product of all stopped spare counts.
* `Tree.charge` proves $P n^d\le d!2^d p$ for every bill, where $n$ is
  total length of units assigned to a particular spare, and $d$ is
  the sum of the shifts **including** that spare. `Tree.Bill.tier`
  yields $P n^i\le p(2s)^i$ for $i\le d$. `Tree.spare_count` proves
  $b\le s(s+1)$ directly by induction with a remaining shift budget.
  The condition `Tree.Large` applies to $zB$ before the local shift.
  This allows `Tree.Bill.depth` to give the stronger bound $d\le s$.
* [Cost.lean](Cost.lean) bypasses the primorial estimate. For an integer
  cutoff $N\ge1$, count small stopped values using the value itself
  as a divisor. Losing at most one power of $N$ for each value below
  $N$ in all tiers, and at most two powers per first-tier value below
  $N^2$, gives `Tree.cutoff`
  $$
      N^{2m_1+m_2}\le P N^{2bN+2N^2}.
  $$
  The two allowances can overlap. Put $t=\log p$ and
  $N=\lceil t^r\rceil$ with $1/3\le r<1/2$. The logarithmic loss is at
  most $32t^{2r}\log t=o(t)$ for fixed $r$. The inequality
  $\log P(t-\log P)\le t^2/4$, followed by choosing $r$ close enough
  to $1/2$ for any requested tolerance, gives `Tree.cost_limit`.
* [Lifts.lean](Lifts.lean) proves coefficient bounds for the normalized
  leaves and propagates them with `Pays.mul`, `Pays.prefactor` and
  `Pays.step`. The threshold is rounded **up** to an integer $Z$.
  `Tree.threshold_large` and `Tree.threshold_bound` justify the size
  and logarithmic estimates for this choice. `Tree.Span.log_bound`
  bounds every length contained in a spare subtree using the charges
  within it. `Tree.located_limit` combines this with the integer cutoff,
  the number and locations of lifts, and the error estimate.

## Word-level certificate

The input to `Tree.located_limit` is `Tree.Located p z`, with $z$ here
the tortoise count. A certificate is required for every sufficiently
large prime and every realized value. A small localized region only
requires $z\le Z^n$ for $n\le2\log p$. The large case needs an actual
tree with prime root count $p$ satisfying `Tree.Truncated`, and a list
of positive lift lengths with product at least $z$ and at most
$2\log p$ items. Give rate zero to lengths at most $Z$, rate one to
lifts within a spare subtree of inclusive shift at least two, and rate
two to the other large lifts contained at the root. The sum of rates
must be at most $2m_1+m_2+3b$. This follows on paper by adding the
two bounds on numbers of large lifts, counting a crossing lift in the
more expensive class.

The bridge uses [Coordinates.lean](Coordinates.lean) and
[Layout.lean](Layout.lean) to construct an interval layout from a
bounded word and its tortoise trace. Indices in the layout are
inclusive. Each trace entry stores its left endpoint and length, so
containment in $[l,r]$ means $l\le i$ and $i+n\le r+1$. Letters
beyond the end of the word are extended by distinct fresh labels.
This preserves the global multiplicity cap without introducing any
new tree nodes. The definition of a node requires agreement of the
global and translated local lift counts on every subinterval.
Descending at a lift removes the parent interval, and descending at a
split removes the disjoint sibling. Thus the abstract interval lemma
in [Interval.lean](Interval.lean) applies to actual word coordinates.

[Localize.lean](Localize.lean) combines the prime path and the
predecessor guard with this layout. If the path descends from the
double-occurrence root, the strict balance drop pays for the possible
loss of one lift. The localized spare contains the entire trace. In
[Accounting.lean](Accounting.lean) the two truncation counts bound
the sum of rates. The geometric certificate goes from a realized
word to a tree. No realization theorem for arbitrary trees is needed.

## Every prime, without an asymptotic threshold

[Finite.lean](Finite.lean) gives the additional unconditional bound

$$
  1\le M(p)\le (2p-1)^{\lfloor\log_2 p\rfloor},
  \qquad |\mathcal J_p|\le M(p)+1.
$$

A tight block and completion give the entry one. Localization and
the spare size bound give a common interval of length at most $2p-1$
for all lifts. There are at most $\lfloor\log_2 p\rfloor$ lifts.
Multiplying their lengths bounds each positive tortoise count, while
zero satisfies the same inequality directly. In particular
`Quarter.row_finite` and `Quarter.height_mem_row` also apply at $p=2$.
