# Replacing the loss by the logarithm of the iterated logarithm count

**Rudik Rompich · Round sixteen · proof draft for review**

Write $n(x)=\log^* x$, the number of natural logarithms needed to reach at most one, and
$$
 \ell(x)=\log(2+n(x)),\qquad R(x)=\frac{(\log x)^2}{\log\log x}.
$$
For the [common-series inventory](../round12/frequency.md#1-a-quantitative-supply-of-small-prime-labels) $V$ and the [full unit inventory](../round14/growth.md) $W$, the proposed estimate is
$$
 \log W(y)\ge\log V(y)\gg\frac{\log y}{\ell(y)} . \tag{1}
$$
For each fixed $B>0$, except for $O_B(X/(\log X)^B)$ positive integers $m\le X$, the double-occurrence row $\mathcal J_m$ contains at least
$$
 \exp\!\left(c_B\,R(X)/\ell(X)\right) \tag{2}
$$
different values each at least that large, for some $c_B>0$. They already occur as positive tortoise counts on words with multiplicities at most two, positive hare count and binary hare sum $m$. Taking $B>1$ gives a density-one set of primes.

The [previous denominator](../round15/subpower.md) was $\exp(A(1+\log\log(n(X)+3))^2)$ for $A>1/(2\log 2)$. The new denominator is smaller than every fixed positive power of that one as $X\to\infty$. It is still unbounded.

## 1. Stopping the initial construction just before the lift

Fix a sufficiently large log mass target $U$. In [the product supply](../round15/products.md#3-promoting-the-product) use the top step $u=U$ and $v=(\log U)^4$. Stop after selecting the products of order $h=k(v)$ and merging duplicates, **before** the final ordinary lift. Since $v^{1/20}$ eventually exceeds $C_0 n(U)$, we have $h=C_0 n(U)$. In the notation of that construction we have mass at least $e^U$, count at most $e^{L_0}$ for $L_0=jF(v)$ with $U\le L_0\ll U$, and
$$
 \log\deg P\le F(v)+\log j=O((\log U)^4)\le L_0/h^{3/2}.
$$
All these products have nonnegative integer coefficients, positive variance, common cut series and unit linear residues. A fresh final maximum is only needed after lifting. Retain a subset of mass between $e^U$ and $e^U+1$ by stopping on first reaching $e^U$. There are at most $e^{L_0}(e^U+1)$ representatives, so the [initial reciprocal sum](separation.md#1-setting-and-one-stage-claim) satisfies $\log\mathcal E_h\le 3L_0$ by integrality.

## 2. Iteration

Start at $k_0=h$, $V_0=3L_0$ (here $V_i$ bounds log reciprocal distance, independently of the inventory $V(y)$). When $k_i$ exceeds a sufficiently large fixed threshold, apply [the one-stage estimate](separation.md) and set
$$
 \begin{aligned}
 t_i&=\log k_i,\quad \eta_i=1/t_i,\qquad
 k_{i+1}=\left\lceil\sqrt{k_i}\,t_i^4\right\rceil,\\
 L_{i+1}&=2L_i+V_i+4\eta_i L_i,\qquad V_{i+1}=U+\eta_i^2 L_i .
 \end{aligned} \tag{3}
$$
The order decreases at least geometrically and $L_i\ge U\ge k_0^{60}$ for large $U$. Also $0\le V_i\le3L_i$ throughout. Use the thinning convention from the one-stage estimate.

Let $s$ be the number of stages. At nonterminal indices
$$
 t_i/2\le t_{i+1}\le t_i/2+4\log t_i+\log 2\le3t_i/4 .
$$
Consequently $\sum_{i<s} (1+\log t_i)/t_i=O(1)$ uniformly, by geometric increase of $t_i$ read backwards (the summand decreases for $t_i>1$). It follows that
$$
 2^s=\frac{t_0}{t_s}\prod_{i<s}\frac{2t_{i+1}}{t_i}\ll t_0 .
$$
The terminal order is bounded and at least two. Moreover $L_i\ge2^i U$, so
$$
 \sum_{i<s}V_i/L_i\le3+\sum_{i=1}^{s-1}(2^{-i}+\eta_{i-1}^2)=O(1).
$$
Dividing (3) by $2L_i$ and multiplying therefore gives
$$
 L_s\ll 2^s L_0\ll U\log(2+n(U)).
$$
This calculation is why the factor two in the one-stage estimate matters. A larger fixed factor would give a larger power of the logarithm.

Each stage uses $K_i=O(k_i(\log k_i)^4)$ and costs $O(K_i^8+K_i\log L_i)$ in log mass. The sum is $o(U)$ by $k_0=C_0 n(U)$ and the bound on $L_s$. Thinning always keeps at least the smaller of the incoming available mass and $e^U$, so it does not affect the lower bound $\exp(U-o(U))$.

## 3. Projection, the dyadic inventory and typical rows

Apply the [bounded-order finish](../round15/terminal.md#4-total-cost-and-final-projection), using only its single steps down to order two and then [the determinant projection](../round15/products.md#4-projecting-the-remaining-coefficients). The bounded number of single steps increases log size by at most a fixed factor and costs $o(U)$ in log mass. Enlarge the log count and degree bounds to $L_*=C U\ell(U)$ with $C$ sufficiently large. The final projection supplies distinct common-series labels in
$$
 \tfrac12 e^{4L_*}<H\le e^{4L_*}
$$
of mass at least $e^{U/3}$, with at most $4C_s$ prime factors even with multiplicity, and inclusion probability at most $e^{-U/3}$ per prime under reciprocal sampling. Indeed every prime exceeds $\exp(L_*/C_s)$, and the probability estimate in [the final projection proof](../round15/products.md#5-from-the-inventory-to-prime-rows) uses $L_*/U\to\infty$. The final ordinary lift provides the fresh maximum, prefix and length conditions there.

For (1) choose $U=c\log y/\ell(y)$ with $4Cc\le1$. Then $L_*\le(\log y)/4$ by monotonicity. Enlarge to equality before the final projection. This proves even
$$
 V(y)-V(y/2)\ \ge\ \exp(c\log y/(3\ell(y))) . \tag{4}
$$
For (2) choose $U=3(B+8C_s+30)\log\log X$ and use $\lfloor\log X/(400L_*)\rfloor$ factors in [the outer second moment and variation](../round15/products.md#5-from-the-inventory-to-prime-rows). Its mass, size, prime and positivity conditions are precisely those established above. Both log cardinality and minimum log height are $\gg_B(\log X)^2/L_*$, proving (2) since $\ell(U)\le\ell(X)$. [Completion](../round8/construction.md) passes to double-occurrence rows.

## 4. Consequences at fixed coefficients

In [the prime-frequency proof](../round15/quarter.md) take $L(X)=\ell(X)$. Its inventory bound follows from (1), and $\ell(X)\to\infty$ with $\ell(X)=o(\sqrt{\log\log\log X})$. The latter follows by stripping three logarithms as there. Thus for fixed $0<c<35/144$ and $\rho=(1-\sqrt{1-4c})/2$, there are at least
$$
 X^{1-\rho+\kappa_c/\ell(X)}
$$
primes $p\in(X,2X]$ each having at least $\exp((c+\kappa_c/\ell(X))R(p))$ distinct values at least this large, for some $\kappa_c>0$. As there, the range extends to $0<c<221/900$ using the smooth-modulus part of [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3). Both ranges are open at their upper endpoints.

The [mixed-row application](../round15/growth.md#4-at-order-one-and-in-the-mixed-rows) also carries over with $\ell(y)$ in place of the previous denominator by (4) and the bounded number of prime factors. In particular the sum of the restricted densities at top multiplicity three over $y/2<b\le y$ is at least $\exp(c'\log y/\ell(y))$ for some $c'>0$.

Neither a fixed positive power for the inventory nor the limiting quarter has been obtained. In (3) the remaining cost comes from spending log scale approximately $L_i$ on new shifts at each square-root reduction, even after the reciprocal distance sum has become small.

For a matching lower bound on the cost under the stated block and scale rules, see [the schedule bound](barrier.md). The [restricted neighbor sum](neighbors.md) and [common-root problem](barrier.md#2-a-test-that-would-bypass-both-charges) are two sufficient conditions for removing the remaining factor. Neither is used in (1)–(4).
