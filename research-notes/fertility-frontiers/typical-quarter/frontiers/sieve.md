# A two-factor transition up to multiplicity coefficient 0.09

**Proof candidate for review · Rudik Rompich research project · 19 December 2026**

## Statement and scope

Let $Q\le X^{109/200}$, $Q>X^{1/2}$, and $(C,Q)=1$. For every such progression and all sufficiently large $X$, the proposed bound is
$$
 \#\{X<n<2X:n\equiv C\bmod Q,\ \Omega(n)\le2,\ \mu^2(n)=1,\
                  p\mid n\Rightarrow p>X^{0.09}\}
 \gg \frac X{\varphi(Q)\log X}. \tag{1}
$$
Here $p$ ranges over primes and $\Omega$ counts with multiplicities. The aim is a dyadic bound in a prescribed class. I make no priority claim for the number-theoretic estimate.

In [the transition draft](../next/transition.md), $Q=kP\le X^{(1+\alpha)/2}$ with $\log Q=((1+\alpha)/2)\log X+O(\log\log X)$, so (1) applies for every fixed $0<\alpha\le0.09$. The modulus includes all primes from 5 through a number comparable to $\log X$ except 7, and all prime divisors are $O(\log X)$. Thus $Q/\varphi(Q)\asymp\log\log X$ by Mertens' theorem. The proposed two-term maximum for width and height survives with $B=2$, with simultaneous lower examples on
$$
 \gg_\alpha X^{(1-\alpha)/2}\frac{\log\log X}{\log X}
$$
indices. This conclusion uses the existing word construction and upper bound. I checked the arithmetic substitution in §3 of the draft. The combinatorial upper bound has separate proof obligations. Formula (1) gives no lower bound for how many of these indices are primes.

## Sieve inputs and audit

The [previous arithmetic deduction](../../../../literature/where-to-go-next.md) used a linear penalty on primes up to a cutoff. Its bilinear levels agree with [Liuying Wu, Lemma 4.1](https://www.dml.cz/bitstream/handle/10338.dmlcz/152456/CzechMathJ_74-2024-2_13.pdf#page=7). The old threshold is consistent with these inputs. Two details worth specifying are the one-sided density condition for the actual primes sieved and the treatment of repeated factors in a bilinear remainder. Here we use the following formulations.

* [H. Iwaniec, *A new form of the error term in the linear sieve*, Theorem 1, pp. 308–310](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=2), as applied in [Wu, Lemmas 2.1–2.2 and §4](https://www.dml.cz/bitstream/handle/10338.dmlcz/152456/CzechMathJ_74-2024-2_13.pdf#page=4). At level $D=MN$, $M,N>1$, and threshold $2\le z\le\sqrt D$, the lower and upper main terms are the expected size times $V(z)$ times $f(s)$ and $F(s)$ respectively, with $s=\log D/\log z$. The error in each sieve function is $O(\eta+\eta^{-8}(\log D)^{-1/3})$ for fixed small $\eta>0$. The remaining errors are boundedly many bilinear sums with bounded separate coefficients of lengths $M,N$ and remainder $r(uv)$. The sieve coefficients are independent of the particular sequence at fixed parameters.
* Use $\mathcal P=\{p:p\nmid Q\}$ and $V(z)=\prod_{p<z,p\in\mathcal P}(1-1/p)$. Iwaniec's one-sided condition on $V(w)/V(z)$ follows by comparison with all primes. Use multiplicative local density $1/d$ for **all** integers supported on $\mathcal P$, including prime powers, in defining the exact remainders. The extra condition (2) on p. 308 of Iwaniec holds since $\sum_{p\ge w}\sum_{j\ge2}p^{-j}\ll1/w$. This allows the repeated-prime version of the remainder directly. For thresholds $z=X^{c}$ with $c$ in a compact subset of $(0,\infty)$,
$$
 V(z)=(1+o(1))\frac Q{\varphi(Q)}\frac{e^{-\gamma}}{\log z}.
$$
Indeed the primes of $Q$ above $z$ have reciprocal sum $O(\log Q/z)$. A two-sided approximation for $V(w)/V(z)$ for every small $w$ would be inappropriate for the primorial-like modulus here.
* For $\mathcal A=\{X<n\le2X:n\equiv C\bmod Q\}$ and $(d,Q)=1$, put $r(d)=\#\{n\in\mathcal A:d\mid n\}-X/(Qd)$. Wu's Lemma 4.1, citing [Iwaniec, *On the Brun–Titchmarsh theorem*, Theorem 5](https://doi.org/10.2969/jmsj/03410095), bounds $\sum_{u\le M,v\le N,(uv,Q)=1} a_u b_v r(uv)$ by $O(X^{1-\epsilon}/\varphi(Q))$ for arbitrary 1-bounded separate coefficients, provided
$$
 X^{2/5}<Q\le X^{2/3-6\epsilon},\quad
 M\le X^{1-3\epsilon}/Q,\quad N\le X^{1/2-4\epsilon}/Q^{3/4}.
$$
Apply the estimate at $2X$ and $X$ and subtract. Coefficients may be zero outside the desired lengths and both endpoint conditions hold for sufficiently small fixed $\epsilon$. If using the alternate sawtooth convention the remainder changes sign everywhere, without changing its bound.

## Choice of parameters

At the limiting modulus $Q=X^{109/200}$ the exponents of the two available lengths approach $91/200$ and $73/800$. Uniformly over (1), choose
$$
 M=X^{91/200-3\epsilon},\qquad N=X^{73/800-4\epsilon},\qquad
 D=MN,\qquad y=M/2,\qquad z=D^{1/6}.
$$
Use $D$ as logarithm base and define
$$
 r=1/6,\quad m=\log_D y,\quad h=\log_D(2X)-m,\quad b=h-r,\quad \tau=2m-h.
$$
The letter $r$ without an argument denotes a number, distinct from the remainder $r(d)$. The limiting values, first taking $X$ large and then $\epsilon$ small, are
$$
 m_0=364/437,\qquad h_0=436/437,\qquad \tau_0=292/437 .
$$
In particular $r<h/2<b<m<1$ with fixed slack for sufficiently small $\epsilon$, and $z>X^{0.09}$.

## A moving cutoff for the smallest prime

The weight below is a rescaling of [Wu's §3 weight](https://www.dml.cz/bitstream/handle/10338.dmlcz/152456/CzechMathJ_74-2024-2_13.pdf#page=6). Our choice $y=M/2$ eliminates the separate large-prime part in that argument. We verify the pointwise inequality directly.

For $n\in\mathcal A$ with all prime factors $\ge z$, write $t_p=\log_D p$ and $s=\min_{p\mid n} t_p$. Define
$$
 W(n)=\tau-(h-2s)_+
      -\sum_{p\mid n,\ p<y}\min(m-h+s,\ m-t_p).
$$
Initially exclude repeated prime factors below $y$. If $s\ge h/2$, every penalty in the sum is the ordinary positive part $(m-t_p)_+$, so for $\Omega(n)\ge3$ their total is at least $3m-\log_D n\ge \tau$. If $s<h/2$, the smallest-prime correction and first penalty together equal $m-s$. If the second smallest factor has logarithm $t\le h-s$, its penalty is $m-h+s$, bringing the total to $\tau$. Otherwise the second and all later factors have uncapped penalties $(m-t_p)_+$, and the same bound $3m-\log_D n$ applies when there are three or more factors. Factors above $y$ contribute zero even when counted repeatedly. Thus positive weight forces $\Omega(n)\le2$, except for the excluded repeats. All weights are at most $\tau$.

By CRT the number of exceptions from a square divisor $p^2$ with $z\le p<y$ is $O(X/(Qz)+y)=o(X/(\varphi(Q)\log X))$. Dropping them from the weighted sum costs at most $\tau$ times this number. Among positive-weight survivors a remaining repeated prime would give $n=p^2$. There are at most $2^{\omega(Q)+1}$ square-root classes of $C$ modulo $Q$ by CRT and at most $1+\sqrt{2X}/Q$ possibilities per class, together $X^{o(1)}$.

To sieve the penalty, for $r\le t<m$ observe
$$
 \min(m-h+s,m-t) = m-\max(t,b)+
   \int_r^{\min(t,h-t)} {\bf1}_{u\le s}\,du\qquad(t=t_p),
$$
where the integral is zero if the upper endpoint is below $r$. The first term uses the threshold $z$, and the integral uses threshold $D^u$. The correction $(h-2s)_+$ is counted once by sieving multiples of each $p$ up to threshold $p$ with weight $(h-2t_p)_+$. Thus its contribution counts precisely the smallest prime divisor, including for a prime power. The penalty decomposition itself holds on every sifted integer.

## From sieve inequalities to one integral

For the lower count use level $D$ and $z=D^r$. For each upper penalty sum, split the primes into dyadic blocks $[P,P')$ truncated to the required range inside $[z,y)$. In the integral term do so at each fixed $u$. In the smallest-prime term replace threshold $p$ by $P$, which only enlarges the count. For any requested threshold $Z$ on the block, use the possibly smaller threshold $Z'=\min(Z,\sqrt{D/P'})$. The upper sieve level is $D/P'$ with parameter split $(M/P')N$, both factors greater than one. This ensures $2\le\log(D/P')/\log Z'\le5$, since a block starts at or above $D^{1/6}$. All thresholds are bounded below by a positive power of $X$, since $D/y=2N$.

For each $p$ in the block apply the same upper sieve to the multiples of $p$ using expected size $X/(pQ)$ and remainders $r(puv)$. The sieve primes are strictly below $p$. The weights and support in $u,v$ can be taken common to the block, so the prime variable folds into the first sequence, of length at most $M$. The number of distinct primes $\ge z$ dividing an integer $\le M$ is bounded by $\log M/\log z$. Consequently the resulting coefficients are bounded, and the bilinear estimate controls each block with a power saving, also after summing over $O(\log X)$ blocks and integrating over a bounded range. The sieve-function errors contribute $O(\eta)+o(1)$ after normalization, since $\sum_{z\le p<y}1/p=O(1)$.

Define
$$
 U(v)=1+\int_3^{\max(3,v)}\frac{\log(w-2)}{w-1}\,dw\quad(0<v\le5),\quad
 L=\log 5+\int_3^5\frac{\log(v-2)}{v-1}\log(5/v)\,dv.
$$
The linear sieve functions in Wu's Lemma 2.2 satisfy $vF(v)=2e^\gamma U(v)$ and $6f(6)=2e^\gamma L$ by changing the order of integration. Put $\mathcal M=2X/(\varphi(Q)\log D)$. In units of $\mathcal M$, the lower count costs $L$ as main term. For a prime of logarithm $t$ and a threshold of logarithm $u$, the upper main term is
$$
 \frac{1}{p}\frac{U((1-t)/u)}{1-t}.
$$
Indeed $U$ is constant below three, so shrinking a threshold to make the sieve parameter two does not change this expression. The dyadic replacements change logarithms by $O(1/\log D)$, which gives an aggregate $o(1)$ error on these compact parameter ranges.

Partial summation over primes gives $dt/t$ in place of $1/p$. Write $J$ for the penalty main term in units of $\mathcal M$. Its formula is
$$
 J=\int_r^m
 \frac{(m-\max(t,b))U((1-t)/r)
        +(h-2t)_+ U((1-t)/t)
        +\int_r^{\min(t,h-t)} U((1-t)/u)\,du}{t(1-t)}\,dt .
$$
The same zero convention applies to the inner integral. We have proved
$$
 \sum W(n)\ \ge\ \mathcal M\big(\tau L-J-O(\eta)-o(1)\big)
$$
over sifted integers, with constants uniform near the limiting parameters.

### A check without floating-point quadrature

Evaluate $J$ at $m=m_0$, $h=h_0$. Write
$$
 A(c)=m\log(c/r)+(1-m)\log\frac{1-c}{1-r}.
$$
Replacing each $U$ by its constant part one makes the numerator $m-t$, whose integral is $A(m)$. For a variable $3\le v\le5$ in the nonconstant part set $c=1/(1+v)$, $w=1-rv$. The three terms contribute only for $t\le w\le1/2<b$. The correction term requires $t\le c<h/2$. In the inner integral $u$ must also be at most $(1-t)/v$, which is below $h-t$ on this range. For $t\le c$ the combined numerator is again $m-t$, and for $c<t\le w$ it is $m-h+(1-t)/v$. Consequently
$$
 \begin{aligned}
 B(v)&=A(c)+(m-h+1/v)\log(w/c)+(m-h)\log\frac{1-c}{1-w},\\
 J&=A(m)+\int_3^5\frac{\log(v-2)}{v-1}B(v)\,dv .
 \end{aligned}
$$
The function $B$ is nonnegative and decreasing by its construction as the integral of nonnegative weights over shrinking domains. The other factor $\log(v-2)/(v-1)$ is increasing on $[3,5]$ since $\log3<4/3$. Thus on each subinterval, opposite endpoints give rigorous upper products for the integral in $J$ and lower products for the integral in $L$. Run [sieve.py](sieve.py) with Python 3 and no optimization flags. It uses rational arithmetic, 2,048 intervals and the convergent odd-power series for $2\operatorname{atanh}((q-1)/(q+1))$ with explicit tail and rounding bounds. The output is

    Lower bound on L in millionths 1684105
    Upper bound on J in millionths 1125030
    Lower bound on margin in millionths 277

The direct rational assertion gives $\tau_0 L-J(m_0,h_0)>1/4000$. Continuity of the displayed integral for $J$ permits choosing a sufficiently small fixed $\epsilon$, then a sufficiently small fixed $\eta$, then all sufficiently large $X$. The weighted lower bound remains positive by a fixed margin after removing the exceptional squares. Each positive term is at most $\tau$. This proves (1), since deleting a possible endpoint removes at most one integer. $\square$

**Limits of verification.** This proof uses the published bilinear estimates, without reproducing their proofs. The rational certificate checks only the final integral comparison. The note was drafted by an OpenAI Codex agent, with no independent referee or Lean verification. The more ambitious prime-only lower bound still requires a method distinguishing primes from semiprimes.
