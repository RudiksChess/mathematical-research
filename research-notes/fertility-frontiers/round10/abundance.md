# How often can prime rows attain the quarter?

Here is a proposed equivalence with a finite word count. It concerns the number of near-extremal primes, leaving room for a much sparser sequence to attain the limsup. The proof uses the [inverse theorem](../round9/inverse.md) and only the classical part of the [prime estimates](analytic.md).

For each prime $a$ let $S_a^{\rm pr}$ consist of the nonzero residues of $D_H(V)$ modulo $a$ from the words
$$
 V=Yv,\qquad H(V)=a,\quad |V|<2a,\quad
 v>\max Y,\quad Y\ne\varnothing,\quad H(Y),T(Y)>0,
$$
with multiplicities at most two. The length bound is automatic at this spare root. Put
$$
 W_{\rm pr}(y)=\sum_{a\le y,\ a\ {\rm prime}} |S_a^{\rm pr}|/a,\qquad
 R(p)=\log^2p/\log\log p .
$$
Call an interval $[X,2X]$ successful at tolerance $\epsilon>0$ if at least $X^{1-\epsilon}$ primes in it have
$$
 \min(\log M(p),\log|\mathcal J_p|)\ge (1/4-\epsilon)R(p).
$$

**Theorem.** The following are equivalent.

1. $\displaystyle\limsup_{y\to\infty}\frac{\log(1+W_{\rm pr}(y))}{\log y}=1$.
2. For every $\epsilon>0$ arbitrarily large intervals are successful at tolerance $\epsilon$.

The equivalence also holds with **liminf** in 1 and **every sufficiently large interval** in 2. Either row statistic alone gives the same criterion. The result does not assert that the exponent is one. A count of $X^{1-o(1)}$ primes could be a vanishing proportion of all primes.

## Necessity at a specified scale

Take successful intervals with $\epsilon=o(1)$ and let $t=\log X$, $L=\log t$. Even if only the cardinality bound was assumed, $|\mathcal J_p|\le M(p)+1$ gives the height hypothesis up to a negligible error. As in [the residue estimate](residues.md), the inverse theorem gives a list of $m\sim t/(2L)$ prime factors with product $A=X^{1/2+o(1)}$ and cofactor $C_{\rm rem}=X^{o(1)}$. Fix any $\tau>0$ and put $y=t^{1+\tau}$. Only $o(t/L)$ of those primes can exceed $y$. Indeed if $k$ do, the log product is at least
$$
 k(1+\tau)L+\log((m-k)!)\ge mL+k\tau L-o(t).
$$
The factorial estimate is uniform over $0\le k\le m$ by Stirling. The smaller primes alone therefore already have log product $(1/2+o(1))t$. Absorb all the removed primes into the cofactor, which stays $X^{o(1)}$. The necessary congruence (12) of the inverse theorem still holds modulo the retained product with the enlarged cofactor.

For $m'=m-k$ retained primes the number of hits is at most
$$
 X^{1+o(1)} W_{\rm pr}(y)^{m'}/m'!.
$$
Indeed one list and cofactor specify one residue class, and the retained primes are distinct. This bound allows the $X^{o(1)}$ choices of cofactor and list length by taking a maximum over the possible lengths. Since $m'!=X^{1/2+o(1)}$, success forces $W_{\rm pr}(t^{1+\tau})\ge t^{1-o(1)}$. For arbitrarily large successful intervals take a limsup and let $\tau$ decrease to zero. For the all-interval version use a diagonal choice of tolerances tending to zero and the fact that $t^{1+\tau}$ sweeps all large real values. This proves necessity in both versions since $W_{\rm pr}(y)\le y$.

## Sufficiency

Assume $W_{\rm pr}(y)=y^{1-o(1)}$ along a sequence, or for every large $y$ in the stronger version. Some dyadic interval $(z,2z]\subset(0,y]$ contributes $y^{1-o(1)}$ by partitioning from the right. Hence $z=y^{1-o(1)}$, and there are $z^{1-o(1)}$ primes $a$ there each with $|S_a^{\rm pr}|=a^{1-o(1)}$ uniformly. To see this, if the interval contributes $B$ discard terms less than $B/(4z)$. At least $B/2$ in weight remains, with individual weights below one.

Fix $13/30<\lambda<1/2$, $\tau>0$, and take $y=(\log X)^{1+\tau}$. From this pool take
$$
 r=\left\lfloor\lambda\log X/\log z\right\rfloor
$$
distinct primes uniformly and set $A$ equal to their product. The inclusion estimate used in [the prime proof](analytic.md) is unchanged because $z=(\log X)^{1+\tau+o(1)}$. We have $A=X^{\lambda+o(1)}$ and CRT gives $\prod_{a\mid A}|S_a^{\rm pr}|=A^{1-o(1)}$ distinct reduced classes, with prime indices $a$ and the multipliers $A/a$ as there.

For some such $A$, all but at most $A^{1-\eta}$ reduced classes are good for a fixed $\eta>0$ depending on $\lambda,\tau$. This follows from test 1. In fact the newer zero-density estimate can be omitted for this weaker conclusion. After the two conductor deletions and the small-conductor estimate in that proof, the remaining zeros have $w=1-\Re\rho\ge\xi>0$. Use just [the classical bound (1.4) recorded by Chen, Gupta and Li](https://arxiv.org/pdf/2507.08296v2#page=2). A bin $[b,c]\subseteq[\xi,1/2]$ contributes mean square at most
$$
 X^{(\lambda+\nu)3c/(1+c)-2b+o(1)} .
$$
Here $\nu$ is the small height exponent in the prime proof. Since $3(\lambda+\nu)<2$, a sufficiently fine fixed mesh makes these exponents uniformly negative. The discarded terms are uniformly $o(1)$ and each bad class needs a fixed positive error. This gives the asserted saving by Chebyshev. The conductor deletions still use [Klurman, Mangerel and Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17).

Consequently $A^{1-o(1)}$ of the attainable classes are good. Their prime sets are disjoint for this **one** modulus, giving in total at least
$$
 A^{1-o(1)}\frac{c_f X}{\varphi(A)\log X}=X^{1-o(1)}
$$
primes. Every such prime permits the variation in [the final construction](analytic.md#from-the-tests-to-a-prime-row). Its size hypotheses there can be relaxed to $X^{o(1)}$ uniformly for $D_H(V),T(V),T(Y)$, since the auxiliary primes have size $X^{1-\lambda+o(1)}$. These bounds hold by $|V|<2a$, $H(Y)\le a$, the [coefficient ratio bound](../round9/transfer.md), and $T(V),T(Y)\le(2a)^{\log_2 a}$. Every counted product has at least $r$ prime factors of size at least $X/(10Ar)$ counting multiplicity. Hence both row statistics have logarithm at least
$$
 \left(\frac{\lambda(1-\lambda)}{1+\tau}-o(1)\right)R(p).
$$
Choose the fixed parameters to approach $1/2$ and zero respectively for any requested tolerance. This proves sufficiency.

## A finite version of the target

Equivalently for the limsup version, for every $\eta>0$ there should be arbitrarily large $y$ with at least $y^{1-\eta}$ primes $a\in(y,2y]$ having at least $a^{1-\eta}$ different feasible offsets. The dyadic argument proves one direction. In the other, summing gives $W_{\rm pr}(2y)\gg_\eta y^{1-2\eta}$. This is a target for a lower-bound construction, or for a uniform upper estimate that would separate frequent near equality from the limsup problem. Small finite counts alone cannot decide it.
