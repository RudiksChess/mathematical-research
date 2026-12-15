# Counting prime hits across many products

**Rudik Rompich · Proof draft for review**

The [single-modulus argument](../round15/quarter.md) keeps one product of small prime counts. When many products are available, overlap can be controlled even though products sharing most of their prime factors give highly correlated conditions. The resulting gain is largest for prescribed pool scales. It need not improve the optimized coefficient when one can instead move the pool very close to $\log X$.

## 1. A frequency curve

Write $R(p)=\log^2p/\log\log p$, fix $0<\theta<1$, and put $y=(\log X)^{1/\theta}$. Suppose a pool of $y^{1-o(1)}$ primes $a\in(y,2y]$ has at least $y^{\delta-o(1)}$ eligible [offsets](prime-transfer.md) at each prime, uniformly. Allow an unbounded sequence of scales and $0\le\delta\le1$. Fix $0<\lambda<5/12$.

**Theorem.** Along these scales, for at least
$$
 X^{1-\lambda(\theta-\delta)_+-o(1)} \tag{1}
$$
primes $p\in(X,2X]$ the set $\mathcal B_p$ has at least
$$
 \exp\big((\theta\lambda(1-\lambda)-o(1))R(p)\big) \tag{2}
$$
distinct values, each at least as large as (2). This also holds for $0<\lambda<13/30$ using the smooth-modulus bound of [Chen, Gupta and Li, Theorem 1.2, v2](https://arxiv.org/pdf/2507.08296v2#page=3). Recall $\mathcal B_p$ consists of the positive tortoise counts at binary hare sum $p$ and positive hare count on words with multiplicities at most two. It lies in the double-occurrence row by [completion](../round8/construction.md).

In particular, with $\beta$ from [the prime transfer](prime-transfer.md), every $0<\delta<\beta/(4+3\beta)$ is available along a sequence. The result also applies to a larger prime-pool exponent supplied by any other method. With no power assumption it gives exponent $1-\lambda\theta$ on a prescribed pool scale. For $0\le\delta<\theta$ the gain in exponent over retaining just one product with the same parameters is $\lambda(1-\theta)$.

## 2. Products and prime counts

Take $r=\lfloor\lambda\log X/\log y\rfloor$ and let $N$ be the number of primes in the pool. Use exactly $H$ offsets at each, choosing
$$
 1\le H\le \log X,\qquad \log H=(\min(\theta,\delta)+o(1))\log y .
$$
For each $r$-element set $I$ of pool primes write $A_I=\prod_{a\in I}a$. Let $\mathcal E_I$ be the integers in $(X,2X]$ which, at each $a\in I$, lie in a class $(A_I/a)u_a\bmod a$ for one of the selected offsets. By CRT this comprises $H^r$ reduced classes modulo $A_I=X^{\lambda+o(1)}$.

For a proportion $1-o(1)$ of these products **every** reduced class contains $\gg X/(A_I\log X)$ primes. This is the [conductor-selection proof](../round12/frequency.md#3-the-selected-product), with the same [fixed-margin check](../round15/quarter.md#2-one-modulus-many-reduced-classes). Specifically $r/N\le y^{-(1-\theta)/2}$ for large $X$. Thus a specified list of $j$ prime factors is included with probability at most $\exp(-j(1-\theta)\log y/2)$. This is at least as strong a saving as the shrinking exponent used there. Choose a fixed $\lambda_0$ strictly between $\lambda$ and $5/12$ (or $13/30$) and a sufficiently small fixed height exponent $\nu>0$. The modulus is below $X^{\lambda_0}$ and all prime factors are below $X^\nu$. Both deletions cost $o(1)$ in proportion, and the explicit formula thereafter is uniform. No averaged distribution theorem over unrelated moduli is needed.

Put $B=\sum_I H^r/A_I$. In logarithmic scale the sum over the retained products is $B X^{-o(1)}$ or larger since the ratio of the largest to the smallest product is at most $2^r$. Consequently for $F(p)=\sum_I 1_{\mathcal E_I}(p)$,
$$
 \sum_{X<p\le2X,\ p\ \mathrm{prime}} F(p)\ge X^{1-o(1)} B,
 \qquad B=X^{-\lambda(\theta-\delta)_++o(1)} .
$$
Indeed $\log\binom Nr=r(\log N-\log r+O(1))$ as $r=o(N)$, and $\log r=(\theta+o(1))\log y$.

## 3. A bound for overlaps

For a fixed $I$, another product $J$ differs in $v=|J\setminus I|$ prime factors. There are at most $H^{r+v}$ compatible CRT classes on the union. On every common prime the intersection of the two allowed sets has at most $H$ members, even with their different multipliers. Since the union modulus is at most $X^{2\lambda+o(1)}<X$,
$$
 |\mathcal E_I\cap\mathcal E_J|\le
 \frac{2XH^r}{A_I}(H/y)^v .
$$
Summing over $J$, the extra factor is bounded by
$$
 \sum_{v=0}^r\binom rv\binom{N-r}v(H/y)^v
 \le\sum_{v\ge0}\frac{(rNH/y)^v}{(v!)^2}
 \le\exp(2\sqrt{rNH/y})=X^{o(1)}. \tag{3}
$$
The second inequality keeps the diagonal of the square of the exponential series. For the final bound $N\le2y$, $r=O(\log X/\log y)$ and $H\le\log X$ suffice. Hence $\sum_{X<u\le2X}F(u)^2\le X^{1+o(1)}B$. Cauchy–Schwarz on the prime first moment gives (1).

Each prime counted has a successful product. The [independent wrap count](../round10/analytic.md#from-the-tests-to-a-prime-row) applies at $Q=X/(10A_I r)$. As in the [abundance proof](../round10/abundance.md#sufficiency), the local binary and tortoise quantities are $X^{o(1)}$ on this scale, so the prime multiset can be recovered from each value. The lower bound for both logarithms is
$$
 r\log Q-O(r\log\log Q+r\log(2r))
 =(\theta\lambda(1-\lambda)+o(1))R(p).
$$
This proves (2).

## 4. A gain on every prescribed scale

For a fixed exponent $0<\delta<\beta_-/3$ supplied by the [planar argument](prime-colors.md), (1)–(2) give a **fixed** positive simultaneous gain over $1-\lambda\theta$ and $\theta\lambda(1-\lambda)$ by increasing $\lambda$ sufficiently little within its open range. In particular, with $\rho=(1-\sqrt{1-4c})/2$ in that range, choosing $\theta$ just below one and $\lambda$ just above $\rho$ gives at least $X^{1-\rho+\kappa}$ prime hits above coefficient $c$ for every $0<\kappa<\rho\beta_-/3$. Here $\beta_-$ is the lower exponent in that argument.

### Comparison using only the preceding round

Let $\ell(X)=\log(2+\log^*X)$. By [the almost-every-prime offset supply](prime-transfer.md), for every fixed $0<\theta<1$ we may use $N\gg y/\log y$ and $H=\lfloor y^{c_0/\ell(X)}\rfloor$ for a sufficiently small fixed $c_0>0$. We can then require simultaneously
$$
 X^{1-\lambda\theta+\kappa/\ell(X)}\ \text{primes},\qquad
 \exp\!\big((\theta\lambda(1-\lambda)+\kappa/\ell(X))R(p)\big)
 \ \text{distinct values each at least that large} \tag{4}
$$
for some $\kappa>0$, at all sufficiently large scales. Indeed run the proof with $\lambda'=\lambda+e/\ell(X)$ for a fixed $0<e<\lambda c_0/(2\theta)$. The analytic margins are unchanged. Now the error in $\log B/\log X$ from the pool size, factorial and product estimates is $O(\log\log y/\log y)$. The cost of (3) in that exponent is $o(1/\ell(X))$ since $H=(\log X)^{o(1)}$. The exponent gain in (1) is therefore $(\lambda c_0-e\theta+o(1))/\ell(X)$, and the coefficient gain in (2) is $(\theta(1-2\lambda)e+o(1))/\ell(X)$. Take a smaller common constant.

For comparison, at fixed coefficient $c=\theta\lambda(1-\lambda)$ and $\delta<\theta$, (1) has exponent $1-c/(1-\lambda)+\lambda\delta$. For $\delta=0$ this decreases with $\lambda$, so optimizing over all pool scales still favors $\theta\uparrow1$. The overlap estimate does not bypass the analytic threshold at $\lambda=13/30$ or imply the unconditional quarter.

## Finite checks

[The diagnostic script](prime-check.py) checks the lift and determinant identities, integer moment sums with CRT rounding, and product overlaps in finite examples. Run `python3 -B prime-check.py` here to reproduce [the output](prime-check.txt). The asymptotic arguments are independent of these tests.
