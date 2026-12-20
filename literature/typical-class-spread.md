# Where the typical quarter meets projection theory and the large sieve

**Working note for Rudik Rompich · prepared with OpenAI Codex**

The [latest branching drafts](../research-notes/fertility-frontiers/typical-quarter/branches/) have two quite different successes. There are many decodable full polynomials, and there are many offsets at one certified prime. The missing implication is a lower bound for *distinct* offsets summed across prime moduli. The calculations here suggest an intermediate test that can be run before searching for primes. They do not change the proposed coefficient of 0.01577.

## 1. Which parts have precedents?

* [Defant and Kravitz, Question 5.4](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf#page=15) ask about the two images of the double-occurrence words separately. Our typical question fixes one preimage count, measures the other on the same words, and then varies the prescribed count over primes. [Khan](https://arxiv.org/abs/2609.05681) studies the intervening stack rules. [Campbell and Rampersad](https://arxiv.org/abs/2604.25811) count subwords up to equivalence. These are relevant combinatorial neighbors. I found no theorem in this search settling the joint density-one asymptotic. The [earlier priority caveats](where-to-go-next.md#1-the-closest-prior-work) remain.
* [Bourgain and Kontorovich, On Zaremba's Conjecture](https://arxiv.org/abs/1107.3776) study which denominators occur from a restricted alphabet, tracking representation multiplicity. [Huang](https://arxiv.org/abs/1310.3772) obtains density one for denominators using partial quotients at most five. Their separation of construction counts, local restrictions and actual represented integers is valuable here. Their continued-fraction matrix products have structure that we have not established for the cut recursion. Density one among integers alone would also permit missing all primes.
* [Bloom and Maynard, Theorem 2](https://arxiv.org/pdf/2011.13266#page=2) bound equal sums of reduced rational numbers by controlling the number with each denominator. For fixed $m$ and at most $n$ fractions per denominator up to $Q$, their bound for $2m$-fold additive energy is $(Qn)^m$ times a polylogarithmic factor. The derivative ratio $d/h$ adds under a separated join. With $\gcd(h,d)=1$, the fractional parts therefore fit the rational model after deduplication. Equality modulo one costs only a factor depending on $m$ by separating the integer parts of the sums and using Cauchy–Schwarz. This helps for dense denominator pools. Repeated copies of one fraction with many different quadratic coefficients require a weighted argument. With disjoint prime pools, CRT already separates the chosen derivative labels. This theorem cannot generate the missing labels or count primes.
* [Johnsrude and Lin, Theorem 1.2](https://arxiv.org/pdf/2406.19473#page=2) give a finite-scale projection estimate over the $p$-adics. The exact dictionary below identifies what to test on the branches. The paper requires nonconcentration across scales. The [earlier review](../research-notes/fertility-frontiers/round17/review.md) also flags the shift restrictions and dimension dependence.

## 2. The shift is a restricted projection

For a positive prefix with weak hare coefficients $(h,d,e)$, multiplication by $(1-u)^{-s}$ gives
$$
 p=d+sh,\qquad e_s=e+sd+\binom{s+1}2h.
$$
For $v=(e-d/2,d,h)$ the projection $(n,m)=(3,2)$ of Johnsrude and Lin is exactly
$$
 \Pi_s^{(2)}v=(v_1+sv_2+s^2v_3/2,\ v_2+sv_3)=(e_s-p/2,p).
$$
This identity holds over the rationals and at every odd auxiliary prime. It gives a practical diagnostic. At each scale measure the largest fraction of inputs lying in any one componentwise residue class of $v$ modulo a prime power. This probes the ball condition in their theorem. Also measure the exact projected pairs, then the residues after reducing the first coordinate at the output prime. The last reduction can identify many different projected points.

For fixed $s$, equal exact outputs from distinct triples require their difference $(a,b,c)=(h-h',d-d',e-e')$ to satisfy $b=-sa$ and $2ac=b(b+a)$, by substitution. For $a\ne0$ the converse holds if $s=-b/a$ is admissible. At the same prime and same shift, $2ac-b(b+a)=2a(e_s-e'_s)$, so congruent offsets with $0<|a|<p$ are detected by divisibility by $p$. With $a=0$, test the last coordinate separately. Cross-shift coincidences need the [invariant test](where-to-go-next.md#a-more-useful-test-for-a-replacement-family).

## 3. An averaged alternative to individual prime progression estimates

Here is a sufficient condition derived from [Montgomery and Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1), also stated in [Harcos, Theorem 1](https://www.renyi.hu/~gharcos/large_sieve.pdf#page=1). It applies to arbitrary weights. The [earlier Fourier method](../research-notes/fertility-frontiers/typical-quarter/large/projections/sieve.md) uses the large sieve on a particular family. The point here is to decide which future families could avoid its high-frequency problem by occupying more classes.

Let $X,H$ be positive integers with $\sqrt X\le H<X/2$. Use normalized keys $(h,d\bmod h,K)$ with $H<h\le2H$, $(h,d)=1$, $K=2he-d(d+h)$, each realized by a feasible prefix satisfying $d+2h\le X$. Then every hit $p\in(X,2X]$ with $p\equiv d\bmod h$ uses an allowed shift. Count each key once. Let $w_{h,a}$ count keys of class $a$ modulo $h$. Put
$$
 W=\sum w_{h,a},\quad V=\sum w_{h,a}^2,\quad M_{\rm eff}=W^2/V,\quad N=\pi(2X)-\pi(X).
$$
Assume $W>0$. Equal weights on $M$ occupied classes give $M_{\rm eff}=M$. Concentrating most of the keys in a few classes reduces this number. Let $T$ count all key–prime hits, including zero offsets.

**Prime prefix counts.** When all $h$ are prime,
$$
 \left|T-N\sum_{h,a}w_{h,a}/h\right|^2
 \le V N (X+4H^2)/H. \tag{1}
$$
Indeed write $S(t)=\sum_{X<p\le2X}\exp(2\pi i pt)$ and $C_{h,a}$ for the prime count in the class. Parseval gives
$$
 \sum_{h,a}|C_{h,a}-N/h|^2
 =\sum_h h^{-1}\sum_{j=1}^{h-1}|S(j/h)|^2.
$$
All fractions here are distinct and $1/(4H^2)$-spaced on the circle. The additive large sieve with the prime indicator and Cauchy–Schwarz against $w$ prove (1). The reference mean is exactly $N/h$ from the constant Fourier term. The variance includes the class zero even though its weight is zero.

**Composite extension.** It suffices that every prime divisor of every $h$ be at least $R\ge2$. The right side of (1) becomes $O(VN(H+X/R))$. Reduce every fraction to denominator $q$. Its total coefficient is bounded by $\sum_{H<h\le2H,\ q\mid h}1/h\le 2/q$. The possible denominators lie in $[R,2H]$. Grouping $q$ in dyadic bands $Q\le q<2Q$, each costs $O(N(X/Q+Q))$ in the unweighted variance by the same spacing proof. Sum the two geometric series. In particular $R\ge X/H$ gives the same order as (1).

**Consequence.** For prime $h$ or these rough composite $h$, the relative error tends to zero if
$$
 M_{\rm eff}\gg X^\epsilon H^3/X
$$
for a fixed $\epsilon>0$, by $N\asymp X/\log X$ and $\sum w/h\ge W/(2H)$. A factor growing faster than $\log X$ instead of $X^\epsilon$ would suffice. This is a sufficient test, never an upper bound on what a more structured method can achieve. At $H\asymp X^{0.8484}$ the power threshold is $1.5452$. The [six-pool family](../research-notes/fertility-frontiers/typical-quarter/branches/frequencies.md) has only $X^{0.84958776+o(1)}$ tuples before taking the extra slopes, and its individual prime factors have exponent $0.1414<0.1516$. It therefore fails both simple screens. Even this hypothetical dense regime would require a separate construction.

## 4. What would actually suffice for the quarter?

Require the above spread and roughness, $H\asymp X^\beta$ with fixed $11/13<\beta<1$, $W=X^{1+\beta+o(1)}$, and $0<|K|\le X^C$ for fixed $C$. Each key gives at most $O_C(1)$ zero-offset hits because such primes divide $K$. Discarding these loses $O(W)=o(WN/H)$. Let $m_{p,a}$ be the remaining multiplicity at a nonzero offset. If
$$
 \sum_{p,a}m_{p,a}^2\le X^{2+o(1)},
$$
then Cauchy–Schwarz gives at least $X^{2-o(1)}$ distinct pairs, since the first moment is $X^{2+o(1)}$. Thus the reciprocal mass on this interval is at least $X^{1-o(1)}$. At every sufficiently large scale this would give the desired exponent in the [transfer draft](../research-notes/fertility-frontiers/typical-quarter/transfer.md). These hypotheses are open. There is no need to require them for every individual prime.

For a smaller milestone, take $\beta=0.51$. Effective class exponent greater than $0.53$ would suffice for placement in this test. To improve on the proposed $0.063087$ reciprocal exponent one also needs $W$ above exponent $0.573087$ and sufficiently small collision loss. For example $W\asymp X^{0.58}$, $M_{\rm eff}\ge X^{0.54}$ and second moment $\le X^{1.07+o(1)}$ would give reciprocal exponent at least $0.07-o(1)$. This benchmark deliberately targets an improvement well below the full quarter. It would not overcome the eleven-thirteenths obstruction for the full target.

## 5. Finite check and decision

[The test](class_spread.py) uses the [mixed-tree grammar](../research-notes/fertility-frontiers/typical-quarter/frontiers/mixed.md) with at least two forks, prime $h$ and $d+2h\le X=32H$. This is a bounded pilot. The scales do not model a fixed $\beta$ asymptotically. It checks (1) in exact rational arithmetic, tests the shift identities at two shifts per input, counts hits by prime sieving, and computes offsets by $K/(2h)\bmod p$.

| $H$ | Active prime counts $h$ | Effective classes | $H^3/X$ | All hits | Distinct nonzero pairs |
|---:|---:|---:|---:|---:|---:|
| 512 | 6 | 9 | 8,192 | 14 | 14 |
| 1,024 | 54 | 102 | 32,768 | 224 | 224 |
| 2,048 | 141 | 316 | 131,072 | 568 | 568 |
| 4,096 | 315 | 888 | 524,288 | 1,603 | 1,603 |
| 8,192 | 674 | 2,043 | 2,097,152 | 3,396 | 3,396 |

Every occupied class in this sample has just one retained key. The experiment therefore offers no evidence of a large supply of independent quadratic choices at a fixed derivative class. In this family, the immediate priority is producing more distinct classes and keys. The [existing upper bound](../research-notes/fertility-frontiers/typical-quarter/frontiers/mixed.md#a-rigorous-stopping-rule-for-this-family) already excludes this fixed grammar as a solution on its own.

Run from the repository root with Python 3.9 or later.

    python3 -B literature/class_spread.py | diff -u literature/class_spread.txt -

[Full transcript](class_spread.txt). The large-sieve deduction is written mathematics. The calculations test finite instances only.
