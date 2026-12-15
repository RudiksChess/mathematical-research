# A factor two per iterated logarithm

Here is a quantitative refinement of the [recursive lower bound](../round9/recursive.md). It replaces the unspecified exponential loss in $\log^* X$ by $2^{\log^* X}$. It still leaves a slowly diverging factor. All logarithms are natural and $\log^* x$ counts logarithms required to reach at most one.

**Proposed theorem.** For every fixed $B>0$, outside $O_B(X/(\log X)^B)$ integers $1\le n\le X$, the double-occurrence row $\mathcal J_n$ contains at least $\exp(c_B R(X)/2^{\log^* X})$ distinct values each at least as large, where $c_B>0$ and
$$
 R(X)=\frac{(\log X)^2}{\log\log X}.
$$
The same statement holds in $\mathcal B_n$, the tortoise counts of nonempty words of multiplicity at most two with positive hare count and binary hare sum $n$. The conclusion therefore holds on a density-one set of primes by taking $B>1$.

Two ingredients lower the cost. We sieve each lifted count so it has only a bounded number of prime factors, and allow all ways of partitioning those primes into labels. We count pairwise collisions by rough divisors of a determinant. No distinguished prime inside each label is needed.

## 1. The invariant and the cost recurrence

Use the [separated joins and ordinary lifts](../round9/recursive.md#1-seeds-and-a-recoverable-rational-number) for which the hare and tortoise series coincide. Write $G=P(z)=b+Du+Eu^2+\cdots$, $z=(1-u)^{-1}$. The integer polynomial $P$ has nonnegative coefficients. A label is a count $b$ and a unit $D\bmod b$, with one chosen realizing word ending at a unique fresh maximum. Its prefix before that maximum is nonempty and positive for both rules. We keep $\deg P\le b+1$. The rational invariant used below is
$$
 N/b,\qquad N=2bE-D(D+b).
$$
Since $N\equiv-D^2\bmod b$ the denominator is exact. If $P$ is nonmonomial then $N$ is positive, being $b^2$ times its normalized exponent variance. All labels below are nonmonomial.

Fix a large absolute integer $C$, large enough for the fundamental lemma used in Section 3. For every sufficiently large real $U$ we will construct a finite set of distinct labels with
$$
 \log b\le F(U),\qquad
 W=\sum_{\rm labels}1/b\ge e^U,\qquad
 \omega(b)\le C,\qquad
 \max_{p\ \mathrm{prime}}\Pr(p\mid b)\le e^{-U}. \tag{1}
$$
Here $\omega$ counts distinct primes and one samples proportionally to $1/b$. The cost will satisfy
$$
 10 C U\le F(U)\ll U\, 2^{\log^* U}. \tag{2}
$$

Choose an absolute $U_0$ sufficiently large in terms of $C$. For $2\le U\le U_0$ use the [standard prime labels](../round8/construction.md) from primes above $e^{2U_0}$ up to a finite cutoff giving reciprocal mass at least $e^{U_0}$. This uses divergence of the prime harmonic series. Their binary sums are $(b^2+6b+1)/4$, their degree at most $b+1$, and their truncated count is two. Use a fixed $F_0\ge10CU_0$ covering the logarithms of all their counts. This constant may be extremely large.

For $U>U_0$ put
$$
 V=(\log U)^4,\quad \delta=1/\log U,\quad
 j=\lceil(1+4\delta)U/V\rceil,\quad L=j F(V),\quad
 A=2L+(1+3\delta)U,\quad F(U)=A+\delta L. \tag{3}
$$
Then $L\ge10CU$. Writing $f(U)=F(U)/U$ gives
$$
 f(U)\le (2+O(1/\log U))f(V)+2 .
$$
The number of reductions is at most $\log^* U+O(1)$. Indeed if an iterate is at most $x^8$ then the next is at most $(8\log x)^4\le(\log x)^8$ for all sufficiently large $x$. Compare with successive ordinary logarithms until that threshold, then at most a bounded number of reductions remain. Also $V\le\sqrt U$ above $U_0$, so the sum of $1/\log U$ along reduction steps is bounded by a convergent geometric sum read backwards. Applying the recurrence to $f+2$ proves (2).

## 2. Counting products before the lift

Draw $j$ labels independently at scale $V$. By (1), the chance of shared primes is at most $\binom j2 C e^{-V}=o(1)$. Discard these failures and forget order. Each remaining collection has product count $b\le e^L$ and binary sum
$$
 D=\sum_i (b/b_i)D_i,
$$
a unit modulo $b$. Its weight is $1/b$ and the total is at least $e^{jV}/(2j!)$.

Given $b$ and its residue $D\bmod b$, at most $j^{Cj}$ collections give this record. Partition the at most $Cj$ prime powers of $b$ into $j$ indexed bins. Coprimality keeps each prime power intact. For the resulting counts $b_i$ the residue modulo $b_i$ equals $(b/b_i)D_i$, determining $D_i\bmod b_i$ uniquely. Thus retaining one representative per record leaves weight at least
$$
 \exp(jV-O_C(j\log j))\ge\exp((1+3\delta)U).
$$
Here $j\log j=O(U/(\log U)^3)$ uniformly. Thin further to reciprocal mass $S$ between $e^{(1+2\delta)U}$ and twice this number by adding terms one at a time. There are at most $e^L S$ representatives.

The product polynomial has degree at most $\sum (b_i+1)\le2b$, since all factors are at least five. Thus $D\le2b^2$ and $0<N\le4b^4$. No comparison between the base constant $F_0$ and a power of $U$ is used here.

## 3. Lifting with controlled collisions

For each retained representative, take all
$$
 e^A<q\le e^{A+\delta L},\qquad q\equiv D\pmod b,
$$
such that all prime divisors of $q$ exceed $Z=e^{4L/C}$ and $(q,N)=1$. The shift $s=(q-D)/b$ is at least two. Join with a tight word of polynomial $z^s$ and append a fresh maximum. The resulting label has count $q$, positive truncated count $b$, and binary sum
$$
 2bD_q=q^2+3bq+N . \tag{4}
$$
The new residue is a unit, since $q$ is odd and coprime to $bN$. The new degree is at most $q+1$ because the degree before lifting is at most the sum of its exponents with multiplicity, which is $q$. The bound $F(U)<4L$ gives $\omega(q)\le C$.

**Reciprocal weights.** For any full dyadic interval $(Y,2Y]$ in this range the progression on squarefree divisors $d$ of the product of primes up to $Z$ outside $b$ has count $Y/(bd)+O(1)$. The [fundamental lemma of the combinatorial sieve, C1–C2](https://websites.umich.edu/lagarias/675notes/Estimate5-2015.pdf) applies with dimension one by Mertens' theorem. Use parameter $C/8$, chosen large enough for relative error below $1/2$. Its absolute remainder is $O(Z^{C/8})=O(e^{L/2})$, negligible against $Y/(b\log Z)$ since $Y/b\ge e^L$. The count of rough elements is therefore $\gg_C Y/(bL)$. The at most $O_C(1)$ prime divisors of $N$ above $Z$ remove $O_C(Y/(bZ)+1)$ choices, negligible as well. There are $\gg\delta L$ full disjoint dyadic intervals. Summing shows that each representative contributes at least $c\delta/b$ in reciprocal mass for a fixed $c>0$. Summing over a dyadic cover before sieving also gives, for each prime $p>Z$ with $p\nmid b$, the upper bound
$$
 \sum_{q:\ p\mid q}\frac1q\ll \frac{\delta L}{bp}+\delta L e^{-A}. \tag{5}
$$
A prime dividing $b$ is automatically absent. Using the log-width $\delta L$ is important for uniformity, since a single dyadic interval could lose a factor $L$ which may be very large relative to $U$.

**Collisions.** Distinct representatives with counts $b,c$ and invariants $N,M$ can agree at $(q,D_q\bmod q)$ only if
$$
 q\mid cN-bM .
$$
This follows from (4) by subtraction. The determinant cannot vanish at such an agreement, since the fractions $N/b$ and $M/c$ are reduced. Their equality would imply $b=c$ and the congruences for $q$ would then imply equal input records. Its absolute value is at most $8e^{5L}$. All prime factors of an eligible $q$ exceed $Z$, so the number of possible $q$ for this pair is $O_C(1)$: the part of the determinant supported on primes above $Z$ has at most $(5L+\log 8)/\log Z$ prime factors with multiplicity, hence a bounded number of divisors. At each $q$ the shift is unique. The total mass lost by retaining one representative per output record is therefore at most
$$
 O_C(e^{2L} S^2 e^{-A})\ll_C S e^{-\delta U}.
$$
This is $o(\delta S)$, leaving more than $e^U$ for large $U_0$. Finally (5), summed and divided by the remaining mass, bounds the probability for any given prime by
$$
 O_C\big(L(e^{-4L/C}+e^{L-A})\big)\le e^{-U}
$$
since $L\ge10CU$. This proves (1) uniformly and closes the induction.

## 4. The outer second moment with multiplicities

Write $t=\log X$, take $U=(B+2C+30)\log t$ and $r=\lfloor t/(100 F(U))\rfloor$. By (2) this is $\gg_B t/((\log t)2^{\log^* X})$. Form unordered pairwise coprime collections $I$ of $r$ labels from (1) without merging equal product records. Write $A_I,D_I$ for the product count and binary sum. We have
$$
 A_I\le X^{1/100},\qquad S_*:=\sum_I1/A_I\ge e^{rU}/(2r!).
$$
Indeed the probability of any shared prime in $2r$ independent draws is $O_C(r^2 e^{-U})$. For two independent collections sampled proportionally to $1/A_I$, the probability of a shared prime across collections is consequently $O_C(r^2 e^{-U})$ by conditioning.

For primes $q\in(X^{1/10},2X^{1/10}]$, use the standard seed and the event
$$
 n\equiv qD_I+A_I(q^2+6q+1)/4\pmod{q A_I}.
$$
Consider the number of events for a uniform integer $1\le n\le X$. Write $V_*=\sum_q 1/q\asymp1/t$, $\mu=S_*V_*$. For the same $q$ two events can hold together only if $4n\bmod q$ identifies the same $A_I<q$ and the same $D_I\bmod A_I$ follows by reducing modulo $A_I$. Thus at most $r^{Cr}$ events can coincide for a fixed one by Section 2. Their total contribution to the second moment before rounding is at most $r^{Cr}\mu$.

For different $q,q'$ the coprime $A_I,A_J$ pairs contribute at most $\mu^2$ before rounding. If $g=(A_I,A_J)>1$, compatibility requires $qD_I\equiv q'D_J\bmod g$. Since $D_J$ is a unit this specifies one class of $q'$ modulo $g$. For fixed $q$ the compatible $q'$ have reciprocal mass at most $2/g$ by counting all integers of the class, because $g<X^{1/10}$. This cancels the extra $g$ in the CRT density. The contribution for these pairs is $O_C(V_*S_*^2 r^2 e^{-U})$. The number of events is at most $2X^{11/100}S_*$, so CRT rounding errors in the first and second moments are $O(X^{-1/2}\mu)$ and $O(X^{-1/2}\mu^2)$ respectively. The expectation is $\mu$ up to the first error.

It follows by Chebyshev that the chance of no event is
$$
 \ll_C r^{Cr}/\mu+t r^2 e^{-U}+X^{-1/2}\ll_B t^{-B},
$$
using $r!\le t^r$, $r\le t$ and the chosen $U$. In particular we never need to bound the new shared-prime probability after collapsing duplicate events.

## 5. Producing distinct values

Discard $n<X^{9/10}$, which costs $O_B(X/t^B)$ integers. In a successful event put $A=qA_I$, and let $D$ be the binary sum before wraps. The factors have counts $a_i\le2X^{1/10}$ and positive truncated counts $b_i\le a_i$. Also $D/A\le\sum_i(a_i+1)$ from the degree bounds. The [shared wraps](../round8/construction.md) permit independent nonnegative $k_i$ giving binary ratio increment $2k_i$ and tortoise count $a_i+2b_i k_i$ in each factor.

Assign an unordered multiset of $r+1$ primes in $[X^{1/2},2X^{1/2}]$ in sorted order. For each assigned prime $l_i$ choose $0\le k_i<l_i$ so $l_i\mid a_i+2b_i k_i$. The quotient is positive and below $X^{1/2}$ since it is at most $a_i/l_i+2b_i$. The product of the counts therefore recovers the entire multiset by unique factorization. The remaining tight exponent
$$
 c=(n-D)/A-2\sum_i k_i
$$
is an integer at least two for large $X$, since $n/A\gg X^{79/100}$ and $r\le t$. Thus each product belongs to $\mathcal B_n\subseteq\mathcal J_n$. The prime number theorem and the factorial bound give at least $\exp((r+1)(t/2-O(\log t))-\log((r+1)!))$ distinct products, all of size at least $\exp((r+1)t/2)$. This proves the theorem.

The factor $2$ per level here comes from paying for all pairs of input records in the determinant estimate. A uniform improvement in the worst-case number of these collisions could lower the base of the loss. The argument gives no fixed positive lower constant on the $R(X)$ scale.

## 6. Finite diagnostics

Run [typical.py](typical.py) with Python 3. The [output](typical.txt) includes 30,300 checks of the lift identity, 20 genuine equal pairs tested against the determinant, and a product-partition test with synthetic dense unit residues reaching multiplicity three. These checks do not establish the asymptotic sieve or recurrence, and no numerical lower threshold is claimed.
