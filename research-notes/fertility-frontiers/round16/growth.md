# The order needed for a power gain

**Rudik Rompich · Round sixteen · proof draft for review**

Use $C_j(Y)$ from [round fifteen](../round15/growth.md), counting distinct normalized order-$j$ common-series records with $Y/2<H\le Y$, unit linear residue, length below $2H$, and a fresh last maximum over a nonempty positive prefix. Records have actual realizing words of multiplicities at most two. Write $n=\log^*Y$.

**Proposed theorem.** For some absolute $\delta>0$, all sufficiently large $Y$ and every integer $j\ge1$,
$$
 C_j(Y)\ \ge\
 Y^{1+\delta\,\min(1,\log(2+j)/\log(2+n))}. \tag{1}
$$
Thus for every fixed $\epsilon>0$ the order $\lceil n^\epsilon\rceil$ already gives a fixed superlinear power at every large dyadic cutoff. The power depends on $\epsilon$. The [earlier one-stage estimate](../round15/growth.md#2-choosing-the-starting-mass) required order comparable to $n$ for this consequence.

## 1. Stop when the requested order is reached

Set $G=\max(1,\log(2+n)/\log(2+j))$. If $j$ is below the fixed stopping threshold in [the logarithm proof](logarithm.md#2-iteration), use (4) there, multiplying the mass by $Y/2$ to bound the number and using monotonicity in $j$. The threshold is absolute, so one can choose a common smaller $\delta$ for these orders.

Otherwise set $U=c\log Y/G$ for a sufficiently small absolute $c>0$. Start as in [Section 1 there](logarithm.md#1-stopping-the-initial-construction-just-before-the-lift). Apply [the reciprocal distance reduction](separation.md) until the first order $k_s\le j+1$, possibly the initial order. Its mass is at least $e^{U-o(U)}$. We claim that the log count and degree bounds are $O(UG)$.

For $s=0$ this is immediate. Otherwise $k_{s-1}>j+1$ and $k_s\ge\sqrt{k_{s-1}}$. The partial product bound from [the iteration](logarithm.md#2-iteration) gives
$$
 L_s\ll 2^s U\ll U\frac{\log k_0}{\log k_s}
 \ll U\frac{\log(2+n)}{\log(2+j)},
$$
using $k_0=C_0\log^*U\le C_0n$. This proves the claim, uniformly in $j$. All representatives are distinct at order $j+1$. Choose $c$ small enough that their log count and log degree are at most $(\log Y)/10$. The [last ordinary lift in a dyadic interval](../round15/growth.md#1-placing-mass-in-a-dyadic-interval) gives
$$
 C_j(Y)\gg Y e^{U-o(U)}/(\log Y)^2 .
$$
The proof there only needs a positive, nonmonomial, unit input with the stated upper bounds. Thus it applies also if no reductions were needed and the inputs are the original products. Since $\log\log Y=o(U)$ uniformly, this proves (1).

## 2. What a counterexample to fixed power would require

For any fixed $0<\delta_0<\delta$ let $j_*(Y,\delta_0)$ be the least order $j\ge1$ at which $C_j(Y)\ge Y^{1+\delta_0}$. Equation (1) gives
$$
 j_*(Y,\delta_0)\le\left\lceil (2+\log^* Y)^{\delta_0/\delta}\right\rceil.
$$
If the full inventory $W(Y)$ is subpolynomial, then $j_*(Y,\delta_0)\to\infty$ for each such fixed $\delta_0$. Indeed any bounded subsequence gives a superlinear power at one fixed order on that subsequence, contrary to the [higher-coefficient lemma](../round14/growth.md#1-higher-coefficients-and-bounded-orders-modulo-primes), since a unit linear coefficient modulo the count implies prime orders at most one.

This confines the transition to a slowly growing range of orders. It does not rule out divergence of the least order. The [distinct restricted histories](orders.md) have a different construction and a sharper exponent at a larger order.

An advantage of the argument over padding to fixed high precision at the very end is that all orders in (1) use actual coprime records from the common-series family. The constants are asymptotic and no small numerical cutoff is inferred.
