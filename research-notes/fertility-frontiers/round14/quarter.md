# The frequency of rows near a quarter and the supply of prime offsets

Put $R(x)=(\log x)^2/\log\log x$. For each prime $a$ let $S_a$ be the nonzero residues $D_H(V)\bmod a$ from words $V=Yv$ with multiplicities at most two, $v$ a fresh maximum, $Y$ nonempty, $H(Y),T(Y)>0$ and $H(V)=a$. The length is below $2a$. This is the [prime inventory](../round10/abundance.md).

Define $\gamma$ as the supremum of $\delta\in[0,1]$ such that, along some sequence $y\to\infty$,
$$
 \#\{a\in(y,2y]:a\ \mathrm{prime},\ |S_a|\ge y^\delta\}=y^{1-o(1)} . \tag{1}
$$
Use zero for the supremum of the empty set. This measures how many choices are available on a sufficiently large pool of different primes. Even unusually rich inventories at a sparse sequence of individual primes can have little effect on (1).

For a prime $p$ set $L(p)=\log M(p)$ or $\log|\mathcal J_p|$, respectively height or log cardinality of the double-occurrence row (with height measured logarithmically). Define
$$
 f=\lim_{\epsilon\downarrow0}\limsup_{X\to\infty}
 \frac{\log(1+\#\{X<p\le2X:p\ {\rm prime},\ L(p)\ge(1/4-\epsilon)R(p)\})}{\log X}.
$$

**Theorem.** For either statistic,
$$
 f\le (1+\gamma)/2,\qquad
 f=(1+\gamma)/2\quad\text{if }\gamma\ge 2/3. \tag{2}
$$
In particular, an observed exponent $f>5/6$ would determine $\gamma=2f-1$. The condition $\gamma\ge2/3$ is open. No unconditional positive lower bound for $f$ is asserted.

## 1. An upper bound from the number of usable primes

It suffices to consider sequences of hits with tolerance tending to zero, by diagonal selection. The [inverse theorem](../round9/inverse.md#5-quantitative-inverse-theorem-for-primes) applies to height, and cardinality implies the same lower height up to a negligible error. Write $t=\log X$ and $l=\log t$. Uniformly along such sequences, there are $m\sim t/(2l)$ distinct primes of product $A=X^{1/2+o(1)}$, offset choices $d_a\in S_a$ and a positive integer $C=X^{o(1)}$ such that
$$
 p\equiv C\sum_{a\mid A,\ a\ {\rm prime}}(A/a)d_a\pmod A. \tag{3}
$$
Fix $\delta>\gamma$ with $\delta\le1$, the case $\gamma=1$ being trivial for the upper bound. For some $\eta>0$ and all large $y$ there are at most $y^{1-\eta}$ primes in (1), or a sequence contradicting the definition would exist. Choose $\tau>0$ with $(1+\tau)(1-\eta)<1$.

Delete primes above $t^{1+\tau}$. There are $o(t/l)$ of them by the [factorial estimate](../round10/abundance.md#necessity-at-a-specified-scale). Also delete primes $a$ with $|S_a|\ge a^\delta$. There are only $O(t^{(1+\tau)(1-\eta)})=o(t/l)$ such primes below the cutoff, by dyadic summation (take $0<\eta<1$). The retained product still has logarithm $(1/2+o(1))t$ by the factorial lower bound on the remaining distinct primes. Absorb all deletions in $C$, still $X^{o(1)}$, and reduce (3) modulo the retained product. Denote this product again by $A$.

There are $X^{o(1)}$ possibilities for $A$. Indeed for any fixed $\xi>0$ the number of sets of $m'\sim t/(2l)$ primes of product at most $X^{1/2+o(1)}$ is bounded by
$$
 X^{(1+\xi)/2+o(1)}\frac{\left(\sum_{a\ge2}a^{-1-\xi}\right)^{m'}}{m'!}
 =X^{\xi/2+o(1)} .
$$
Sum over $O(t)$ values of $m'$ and let $\xi$ decrease to zero. For each remaining $A,C$ there are at most $A^\delta$ offset tuples. Each specifies at most $1+X/A$ integers in the interval. Letting $\delta$ decrease to $\gamma$ proves the upper bound. This argument strengthens the [reciprocal mass bound](../round10/residues.md#result) because (1) implies $\beta_{\rm pr}\ge\gamma$ by summing just over that pool.

## 2. Attainment for a sufficiently rich inventory

Suppose $\gamma\ge2/3$. Fix $7/15<\lambda<1/2$, $\tau>0$, and take
$$
 2-\frac{2}{3\lambda}<\delta<\gamma .
$$
Use a sequence of pools from (1), taking $X=\exp(y^{1/(1+\tau)})$. The [exceptional-class estimate, test 1](../round10/analytic.md#three-sufficient-tests-for-a-good-class) supplies a product $A$ of $\lfloor\lambda\log X/\log y\rfloor$ distinct pool primes with $A=X^{\lambda+o(1)}$ and at most
$$
 A^{2-2/(3\lambda)+\epsilon'}
$$
bad classes, for arbitrarily small fixed $\epsilon'>0$. In this range the estimate needs only the classical zero-density bounds [recorded in (1.4)–(1.5)](https://arxiv.org/pdf/2507.08296v2#page=2). To check this, in the proof of test 1 take $F(w)=\min(3w/(2-3w),3w/(1+w))$. The crossing $w_0=2/3-\lambda$ lies below $1/4$. The first branch applies up to $1/4$ and both active derivatives are at most $96/25<4$ on their respective intervals. Thus $F(w)-2w/\lambda$ decreases as required in the mean-square argument.

The product of the available offset counts is at least $A^{\delta-o(1)}$. They give distinct reduced classes by CRT with $C=1$. Choosing $\epsilon'$ below the strict exponent gap, at least half are good for large $X$, each giving $\gg X/(A\log X)$ primes. This yields at least
$$
 X^{1-\lambda+\lambda\delta-o(1)}
$$
different primes. On each the [wrap construction](../round10/analytic.md#from-the-tests-to-a-prime-row) gives both statistics at least $(\lambda(1-\lambda)/(1+\tau)-o(1))R(p)$. Its size estimates allow $X^{o(1)}$ local counts as explained in [the abundance proof](../round10/abundance.md#sufficiency). Let $\lambda\uparrow1/2$, $\tau\downarrow0$ and $\delta\uparrow\gamma$ through fixed parameters. Even at $\gamma=2/3$ the strict interval for $\delta$ stays nonempty at each stage. This proves (2).

## 3. A limitation on two current constructions

For any restricted choice of local inventories the counting argument in Section 1 still applies to near-quarter hits admitting (3) with those inventories, $m\sim t/(2l)$, $A=X^{1/2+o(1)}$ and $C=X^{o(1)}$. An exceptional subset of $o(t/l)$ entries is harmless by the same deletion argument.

If the cumulative number of possible unit labels through $Y$ is at most $Y^{s+o(1)}$, where $1\le s\le2$, then $\gamma\le s-1$ since a pool in (1) needs at least $y^{1+\delta-o(1)}$ labels. Thus even perfect projection of the [restricted histories](pressure.md) can supply at most $X^{\alpha/2+o(1)}$ such prime hits, with $\alpha/2<263/458$. For the [specified family with side factors](side.md) the analogous exponent is at most $127/180$. These bounds concern the use of these histories as the prime labels themselves. Further operations producing new prime labels could evade them. Neither bound precludes a sparse subsequence attaining the quarter.
