# A sharp frequency bound for the original single-level construction

These are written deductions for review. The quantitative lower bound uses [Chen, Gupta and Li, version 2](https://arxiv.org/abs/2507.08296v2), a preprint. No Riemann hypothesis is assumed except in the explicitly conditional paragraph. The upper bound below applies **only to the formula in [round 8](../round8/construction.md)**. In particular it imposes no restriction on alternative seed congruences or recursively nested constructions.

## A frequency theorem

For a prime $p$, let $E_p$ be the union of the second counts
$$
 \prod_{i=1}^r(a_i+4k_i),\qquad
 p=D+A(2\sum_i k_i+b),\quad b\ge2,\quad k_i\ge0,
$$
over all choices of the allowed odd labels $a_i\ge5$ from the original construction, with $r\ge1$, $A=\prod a_i$ and $D=\sum_i(A/a_i)(a_i^2+6a_i+1)/4$. All parameters in the construction are integers. Thus $E_p\subseteq\mathcal B_p\subseteq\mathcal J_p$. Put $M_E(p)=\max(E_p\cup\{1\})$ and $R(p)=\log^2 p/\log\log p$. Use natural logs throughout.

For $0<c\le1/4$ set $\rho(c)=(1-\sqrt{1-4c})/2$. Then
$$
 \#\{x<p\le2x:\log M_E(p)\ge cR(p)\}\le x^{1-\rho(c)+o(1)}.\tag{1}
$$
The same upper bound holds if we count primes with $|E_p|\ge\exp(cR(p))$. For **each fixed $0<c<221/900$**, both counts are
$$
 x^{1-\rho(c)+o(1)}.\tag{2}
$$
The lower assertion in (2) follows from the smooth-modulus input below. The exact endpoint $c=221/900$ is excluded from (2). The argument there would need control of rates or a stronger lower bound. The exponent in (2) concerns primes meeting the running threshold, not the proportion of values in an individual row.

### Upper bound independent of any prime distribution theorem

Write $L=\log x$, $l=\log L$. For a contributing prime, $A<p$ and the labels must be pairwise coprime. A prime dividing two labels would divide every summand of $D$ and hence $p$, impossible since it is smaller. In particular the labels are distinct. The bounds $a_i\le4p/A$ and $k_i\le p/(2A)$ follow termwise from the defining relation. Hence
$$
 \log T\le r\log(6p/A).
$$
Since $A\ge r!$, we have $r\le(1+o(1))L/l$. A hit at level $c$ also forces $r\gg_c L/l$. Set $u=rl/L$ and $v=\log A/L$. Stirling gives $v\ge u-o(1)$ uniformly, while
$$
 c\le u(1-v)+o(1)\le u(1-u)+o(1).
$$
In particular $r\ge(\rho(c)-o(1))L/l$. This already precludes any fixed $c>1/4$ eventually.

For each unordered tuple there is only one class $D\bmod A$. Since $A\le2x$, the number of integers in the interval in this class is at most $3x/A$. Distinctness of the labels saves a full factorial. For $r\asymp_c L/l$,
$$
 \sum_{\{a_i\}:\, A\le2x}\frac1A
 \le \frac{(2x)^{1/l}}{r!}\left(\sum_{m\ge1}m^{-1-1/l}\right)^r
 \le \frac{(2x)^{1/l}(1+l)^r}{r!}
 = x^{-u+o(1)}
$$
where the last relation describes the upper expression. Sum over $r$ to obtain (1). Since $|E_p|\le M_E(p)$, no multiplicity estimate for the union over tuples is necessary.

### The sparsity obstruction at a quarter

If a sequence of hits has $c=1/4-o(1)$, the inequalities force $u,v=1/2+o(1)$. For any shrinking tolerances around these parameters, the total number of candidate unordered tuples in this window, before imposing the prime condition, is at most
$$
 x^{1/2+o(1)}\sum_{r=(1/2+o(1))L/l}\sum_{\{a_i\}:\, A\le2x}\frac1A=x^{o(1)}
$$
as an upper estimate. There are at most this many target residue classes. Their expected combined main term in a prime number theorem, even before accounting for overlap, is at most $x^{1/2+o(1)}$ by $A/\varphi(A)=A^{o(1)}$. Thus a total absolute error of size $x/\log^C x$ over a larger family alone cannot certify even one hit. This is a precise limitation of a direct averaging argument. It does not rule out exploiting cancellation, a lower-bound sieve or additional structure of the specific classes.

## Checking the analytic input and closing a uniformity issue

In [round 8](../round8/extremes.md), fix $0<\lambda<13/30$ and $\tau>0$. Sample
$$
 r=\left\lfloor\frac{\lambda}{1+\tau}\frac{L}{l}\right\rfloor
$$
distinct primes uniformly without replacement from $(L^{1+\tau},2L^{1+\tau}]$. Then $A=x^{\lambda+o(1)}$ uniformly. The size and smoothness substitutions in [CGL v2, Corollary 1.4, p. 4](https://arxiv.org/pdf/2507.08296v2#page=4) satisfy its displayed conditions with $h=x$, a fixed sufficiently small $\epsilon>0$ and $q_1=q=A$. The phrase about uniformity of the zero-free condition needs to be used on the selected family. The paper states that the corollary follows by a smoothed explicit formula. A bare $(qT)^{o(1)}$ factor from Theorem 1.2 cannot automatically be absorbed by a saving of only $(\log x)^{-c}$. The following separate argument gives exactly the **lower bound needed here** directly from Theorem 1.2. It avoids relying on that uniformity interpretation or assuming a quantitative rate in its $o(1)$.

Choose a fixed $0<\nu<\min(1/100,(13/30-\lambda)/3)$ and put $Z=x^\nu$. Use [Klurman, Mangerel and Teräväinen, Lemma 7.3, p. 17](https://arxiv.org/pdf/1909.12280#page=17) in the form
$$
 \sum_{d\le Q}\sum_{\chi\bmod d}^{*}N(1-w,T,\chi)\ll(Q^2T)^{3w}
 \qquad(0\le w\le1/2).\tag{3}
$$
Here $N$ counts nontrivial zeros with multiplicity through height $T$ and real part at least $1-w$. The star denotes primitive characters.

* For conductors $1<d\le Z$, take $\eta=\kappa l/L$ with $0<\kappa<\tau/10$. By (3) even at $Q=T=x$ there are $O(L^{9\kappa})$ primitive characters with a zero of real part at least $1-\eta$. For each conductor pick one prime divisor. The probability that $A$ contains that prime is $O_\tau(L^{-\tau})$. A union bound discards $o(1)$ of the products.
* For $Z<d\le x$, a conductor dividing $A$ is squarefree and must contain at least $\nu L/((1+\tau)l+\log2)$ distinct primes from the sampling interval. The probability that **all** these primes are selected is at most $(r/P)^{\omega(d)}$, where $P$ is the size of the prime pool. This follows by multiplying the successive conditional inclusion probabilities, each at most $r/P$. It is at most $x^{-\nu\tau/(1+\tau)+o(1)}$. Choose a fixed $0<\xi<\min(1/4,\nu\tau/(20(1+\tau)))$. Equation (3) at $Q=T=x$ counts $O(x^{9\xi})$ primitive characters with a zero of real part at least $1-\xi$. Another union bound discards $o(1)$ of the products.

Fix one surviving $A$. For a nonnegative smooth function $f$ compactly supported in $(1,2)$ with positive integral, its Mellin transform $\widehat f(s)$ decays faster than any power of the height on bounded strips. The standard smoothed explicit formula for primitive nonprincipal characters gives
$$
 \sum_n \Lambda(n)\chi(n) f(n/x)
 =-\sum_{\rho} x^\rho\widehat f(\rho)+O_f(\log(2dx)).
$$
For example this follows by inserting $-L'/L$ on the line $\Re s=2$ and shifting to $-1/2$ using the functional equation. The possible zero at zero contributes $O_f(1)$ and the integral on the new line is $O_f(x^{-1/2}\log(2d))$. Standard zero counting gives $O((T+1)\log(d(T+2)))$ zeros per character through height $T$. Use heights avoiding zeros in shifting the contour. For the underlying formulas see [Davenport, *Multiplicative Number Theory*, cited in CGL](https://arxiv.org/pdf/2507.08296v2#page=58). Induction to modulus $A$ costs $O_f(\log^2 x)$ per character by removing prime powers at the excluded primes. The principal character is treated directly by the ordinary prime number theorem. Each primitive character of conductor dividing $A$ induces exactly one character modulo $A$.

Sum the absolute zero contributions over nonprincipal characters, normalized by $x$. The tail beyond $Z$ is negligible by rapid decay, taking sufficiently many integrations by parts depending on $\nu$. Zeros to the left of or on the critical line up to $Z$ contribute $O(x^{-1/2}AZ\log x)=o(1)$. For those with $\Re\rho>1/2$:

1. At small conductors $d\le Z$, no zero has $w=1-\Re\rho\le\eta$. At height $Z$, (3) gives cumulative count $\ll x^{9\nu w}$. On intervals $[\eta+j/L,\eta+(j+1)/L]$ the contribution is therefore $\ll \exp(-(1-9\nu)(\eta L+j))$. The sum tends to zero.
2. At larger conductors $w>\xi$. Since $A$ is $Z$-smooth, [CGL v2, Theorem 1.2, p. 3](https://arxiv.org/pdf/2507.08296v2#page=3) bounds the cumulative count at any fixed $w<1/2$ by $x^{\theta w+o(1)}$, with $\theta=(30/13)(\lambda+\nu)<1$. The same bound at $w=1/2$ follows from ordinary zero counting since $\theta/2>\lambda+\nu$. Partition $[\xi,1/2]$ into finitely many fixed intervals $[a,b]$ with $\theta b-a<0$, possible because $\xi>0$. Each contributes $O_f(x^{\theta b-a+o(1)})=o(1)$. This argument requires no uniformity in a moving $w$.

Orthogonality now gives the weighted prime sum in every reduced class modulo $A$ as $(\widehat f(1)+o(1))x/\varphi(A)$. Removing higher prime powers costs $O_f(\sqrt{x}\log^2 x)$, negligible since $\lambda<1/2$. The required class therefore contains at least $x^{1-\lambda-o(1)}$ primes in the dyadic interval.

## Matching the exponents

For every such prime the size conditions of [the original counting lemma](../round8/construction.md) hold, since $D/A\ll r L^{1+\tau}$ and $p/A=x^{1-\lambda+o(1)}$. It gives
$$
 \log |E_p|\ge\left(\frac{\lambda(1-\lambda)}{1+\tau}-o(1)\right)R(p).
$$
For fixed $c<221/900$, take $\lambda$ arbitrarily close to $\rho(c)$ from above and then $\tau>0$ small enough to make the displayed constant strictly greater than $c$. This proves (2). Under GRH the usual square-root error for primes in arithmetic progressions would give the same conclusion for all fixed $c<1/4$.

I found no applicable unconditional individual-modulus statement reaching $\lambda=1/2-o(1)$ in the literature checked. The [version history of CGL](https://arxiv.org/abs/2507.08296) lists v2 dated 27 July 2026. Recent work on [averages over smooth moduli](https://arxiv.org/abs/2505.09629) and [distribution exponents](https://arxiv.org/abs/2505.00653) does not directly supply the required sparse varying class. This was a targeted search, not a complete literature review. The full unconditional quarter remains open by this approach.
