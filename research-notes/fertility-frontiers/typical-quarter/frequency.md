# How much failure would refute the typical quarter?

**Rudik Rompich · proposed implications for review**

Use the [cumulative offset weight](transfer.md) $U$ and exponent $\rho$. Let $N_e(X)$ count primes in $(X,2X]$ satisfying $\log M(p)\ge(1/4-e)R(p)$. One can instead require the width inequality or require at least $\exp((1/4-e)R(p))$ distinct entries each at least that large. The upper arguments below apply to height, also to width by $|\mathcal J_p|\le M(p)+1$. The lower arguments supply all three versions together.

## 1. A dichotomy

Subject to the [inverse theorem](../round9/inverse.md#5-quantitative-inverse-theorem-for-primes) and [transfer](transfer.md), one of the following holds.

* If $\rho=1$, for every $0<e<1/4$ all but $O_e(X^{1-\kappa_e})$ primes in every sufficiently large interval qualify, for some $\kappa_e>0$.
* If $\rho<1$, for each fixed $\nu>(1+\rho)/2$ there is **one fixed tolerance** $e>0$ such that $N_e(X)\le X^\nu$ on an unbounded sequence of intervals.

In particular a failure of density one cannot consist solely of a small fixed positive proportion of failures at each tolerance while a positive proportion succeeds at every tolerance and scale. For the first alternative apply the transfer with a slightly larger coefficient to absorb $R(p)/R(X)=1+o(1)$.

To prove the second alternative choose $\tau,\xi>0$ with $1/2+(1+\tau)(\rho+\xi)/2<\nu$. Take $y_i\to\infty$ with $U(y_i)\le y_i^{\rho+\xi}$ and $X_i=\exp(y_i^{1/(1+\tau)})$. If no such fixed $e$ works along a subsequence, choose $e_i\downarrow0$ sufficiently slowly that $N_{e_i}(X_i)>X_i^\nu$ eventually. Put $t=\log X_i$. By [the specified-scale counting argument](../round10/abundance.md#necessity-at-a-specified-scale), each hit has $m\sim t/(2\log t)$ distinct prime labels at most $y_i$ with product $A=X_i^{1/2+o(1)}$ and cofactor $C=X_i^{o(1)}$. The label residues and $C$ fix one residue class modulo $A$. Summing the resulting $O(X_i/A)$ bound over unordered lists, then taking the maximum over possible lengths, gives
$$
 N_{e_i}(X_i)\le X_i^{1+o(1)}\max_m U(y_i)^m/m!
 \le X_i^{1/2+(1+\tau)(\rho+\xi)/2+o(1)}.
$$
The uniform little-oh bounds follow by taking a contradicting sequence of hits otherwise. This contradicts the choice of $\nu$.

## 2. The full frequency formula on subsequences

For the separate question about the **best** intervals define
$$
 \gamma=\sup\{\delta\in[0,1]:\#\{y<a\le2y:\ a\text{ prime},\ |S_a|\ge y^\delta\}
 =y^{1-o(1)}\text{ along some }y\to\infty\}.
$$
Then the proposed formula is
$$
 \lim_{e\downarrow0}\limsup_{X\to\infty}
 \frac{\log(1+N_e(X))}{\log X}=\frac{1+\gamma}{2}.
$$
[Round 14](../round14/quarter.md) gives the upper bound, with the lower bound there restricted to $\gamma\ge2/3$. The uniform progression estimate removes that restriction as follows.

For $0\le\delta<\gamma$, take the indicated pool of small primes. When $\gamma=0$ take $\delta=0$ directly, using [the standard words](../round8/construction.md) of counts $a$ and $4D\equiv1\bmod a$ for all primes $a\ge11$. Fix $\tau>0$, $0<\lambda<1/2$, put $X=\exp(y^{1/(1+\tau)})$ and $r=\lfloor\lambda\log X/\log y\rfloor$. There are enough primes to choose any one $r$-subset, of product $A=X^{\lambda+o(1)}$. The offset assignments give at least $y^{r\delta}$ different reduced classes modulo this **single** $A$ by CRT. The estimate for $\psi$ in [Section 2 of the transfer](transfer.md#2-distribution-of-the-auxiliary) gives $\gg X/(A\log X)$ primes per class since $\lambda<1/2$ is fixed. This use takes the absolute error directly, with relative error $O(X^{\lambda-1/2+o(1)})$.

On each such prime use [the wraps](../round10/analytic.md#from-the-tests-to-a-prime-row) with $Q=X/(10rA)$, without an auxiliary. Both log bounds are at least $(\lambda(1-\lambda)/(1+\tau)-o(1))R(p)$ while the number of primes is at least $X^{1-\lambda+\lambda\delta-o(1)}$. For each fixed tolerance choose $\lambda$ close enough to $1/2$ and $\tau$ small enough. Letting the parameters approach their endpoints gives the claimed lower bound. Neither an exponent of one for this best-interval statistic nor a proof of the leading limsup alone implies typicality at every scale.
