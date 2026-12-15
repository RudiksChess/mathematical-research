# Large prime rows from products with a zero-free region

**Proposed result, using Chen–Gupta–Li v2.** Put $R(x)=(\log x)^2/\log\log x$. For every $\epsilon>0$ and every sufficiently large real $x$, there are at least $x^{17/30-\epsilon}$ primes $p\in(x,2x]$ for which
$$
 \log |\mathcal J_p|\ \ge\ \log|\mathcal B_p|\ \ge\
 (221/900-\epsilon)R(p).
$$
The same assertion holds for $\log M(p)$ after allowing an arbitrarily small further loss. Thus the lower bound $221/900=0.24555\ldots$ is for both limsups. This argument uses a recent analytic preprint. It is a written deduction for independent checking, with no GRH assumption.

## Inputs and parameter checks

1. [Klurman, Mangerel and Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) give the log-free density bound
   $\sum_{d\le Q}\sum_{\chi\bmod d}^*N(\sigma,T,\chi)\ll (Q^2T)^{3(1-\sigma)}$
   for $1/2\le\sigma\le1$, using a fixed exponent larger than $12/5$. The star restricts to primitive characters. The absence of a power of $\log Q$ outside the exponent matters here.
2. Use the smooth-modulus clause of [Chen, Gupta and Li, Corollary 1.4, v2](https://arxiv.org/pdf/2507.08296v2#page=4) with $h=x$. Fix a small $\delta>0$. For $q<x^{13/30-\delta}$ with largest prime factor at most $x^{13/30-\delta/2}/q$, it suffices that the product of the Dirichlet $L$-functions modulo $q$ have no zeros in $\Re s\ge1-\eta$ up to height $x^{\delta/3}$, uniformly with $\eta\log x\to\infty$. Indeed $T_0=1$ and $x/\varphi(q)\ge x^{17/30+\delta}$. The auxiliary divisor in the general statement may be taken to be $q$ itself. The smooth clause gives
   $$
   \psi(2x;q,a)-\psi(x;q,a)=(1+o(1))x/\varphi(q)
   $$
   for reduced classes. We apply this only within a family satisfying the zero-free hypothesis with a common width. The zero-free region for the zeta factor follows from the [Vinogradov–Korobov bound](https://arxiv.org/abs/2212.06867).

## Selecting the modulus

Fix $0<\lambda<13/30$ and $\tau>0$, and take $\delta=(13/30-\lambda)/2$. Set
$$
 r=\left\lfloor\frac{\lambda}{1+\tau}\frac{\log x}{\log\log x}\right\rfloor,\qquad
 y=(\log x)^{1+\tau}.
$$
Choose a uniformly random $r$-element subset of primes in $(y,2y]$ and let $A$ be its product. The prime number theorem gives $\gg y/\log y$ choices per individual factor. Uniformly $\log A=(\lambda+o(1))\log x$, and any specified prime occurs with probability $O_\tau((\log x)^{-\tau})$. This last small probability is the reason for allowing $\tau>0$.

Put $\eta=\kappa\log\log x/\log x$ with $0<\kappa<\tau/10$. Input 1 at $Q=T=x$, $\sigma=1-\eta$, gives at most $O((\log x)^{9\kappa})$ primitive characters with a zero in the indicated strip up to height $x$. For each such character of conductor $d>1$, choose any prime dividing $d$. The chance $d\mid A$ is at most the chance that this prime was selected. The union bound gives $O_\tau((\log x)^{9\kappa-\tau})=o(1)$. The conductor-one factor is harmless because the classical zeta zero-free width at height $x$ is $\gg(\log x)^{-2/3}(\log\log x)^{-1/3}\gg\eta$. Passing to induced characters introduces Euler factors with zeros only on $\Re s=0$.

Consequently a proportion $1-o(1)$ of the products meet the required zero-free condition, even up to height $x$. They satisfy both size and smoothness requirements of input 2, since $2y=x^{o(1)}$ and $\eta\log x\to\infty$. We need just one product at each $x$.

## From primes to counts

For that product form $D$ as in [the construction](construction.md). Its class is reduced. Input 2 yields $\gg x/(A\log x)$ primes $p\in(x,2x]$ in the class, since all proper prime powers contribute $O(\sqrt x\log^2 x)=o(x/A)$. This is at least $x^{17/30-\epsilon}$ for large $x$. We have $D/A=O(ry)$, so the hypotheses for (2) hold with $\log Y=(1-\lambda+o(1))\log x$. Hence uniformly for these primes
$$
 \frac{\log|\mathcal B_p|}{R(p)}
 \ge \frac{\lambda(1-\lambda)}{1+\tau}-o(1).
$$
Choose fixed $\lambda$ sufficiently close to $13/30$ from below and fixed $\tau$ sufficiently small, then let $x$ grow. The endpoint product is $13\cdot17/30^2$. Finally $M(p)\ge|\mathcal J_p|-1$.

## What is still missing

The same argument under GRH reaches $1/4$, by taking $\lambda<1/2$ and using the classical $O(\sqrt x\log^2 x)$ error for $\psi$ in progressions (see [Dudek, Grenié and Molteni](https://arxiv.org/abs/1606.08616) for related explicit bounds). Unconditionally the random choice above handles zeros near one. It does not by itself improve the density exponent for zeros further left. Reaching $1/4$ by this construction would follow from finding one product with $\log A\sim(\log x)/2$, $r\sim(\log x)/(2\log\log x)$ and a prime of size $x^{1+o(1)}$ in the specific class $D(A)$. Generic averaged results with errors of order $x/\log^C x$ cannot be substituted directly, since these products are sparse and the target class varies with the product.

An independent fallback uses [Chang, Corollary 11](https://arxiv.org/pdf/1201.0299#page=39). Take the first $r$ primes $1\bmod4$, product $A$, and let $Q=A2^j$ with $2^j\in[2A^{5/12},4A^{5/12})$. Lift $D$ to an odd residue in $[Q/2,Q)$ so it is coprime to $Q$. The largest prime divisor of $Q$ has logarithm $o(\log Q)$. Chang gives a prime of size between $A^{17/12}$ and $A^{17/5+o(1)}$. As $\log A\sim r\log r$, (2) gives at least $60/289$ for the limsup, the minimum of $(b-1)/b^2$ on $[17/12,17/5]$. This fallback does not give the dyadic count.
