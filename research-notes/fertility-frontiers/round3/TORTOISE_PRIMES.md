# Short tortoise witnesses for almost all primes

Proposed written result for independent review. The emphasis is on prime fertilities, where simply multiplying witnesses for proper factors of $f$ does not help. No uniform sublinear bound for every $f$ is claimed.

**Claim.** Let $k\ge2$ be fixed. Let $M=M(X)$ satisfy $5\le M\le X^{1/4}$. All but
$$O\!\left(\frac{X\log M}{(\log X)^2}\right)$$
primes $p\in(X/2,X]$ admit a $k$-uniform tortoise witness of length $O_k(p/M)$. Among all integers in this interval, at most $O(X\log M/\log X)$ exceptions remain.

Thus for any fixed $A>0$ the length is $O_k(f/(\log f)^A)$ for a density-one set of integers and a relative-density-one set of primes, by taking $M=(\log X)^A$ and summing over dyadic intervals. More strongly, one may take $M=\exp(\sqrt{\log X})$ to get a relative exceptional fraction $O(1/\sqrt{\log X})$. Here we use the [prime number theorem](https://dlmf.nist.gov/27.12) for the size of each dyadic prime interval. These are asymptotic upper bounds on witness length, not the computational complexity of finding a divisor.

## A divisor of a shifted integer

Let $4f-1=qL$ with $5\le q\le L$, both odd. If $L\ge q+6$, put
$$
b=(q-5)/2,\qquad c=(L-q-6)/4.
$$
Both are nonnegative integers since $qL\equiv3\pmod4$.

Use the tortoise cut series $G_W=\sum_{j\ge0}C_j(W)t^j$ from [the preceding note](../TORTOISE.md), with $z=1/(1-t)$. Appending a fresh maximum replaces $G$ by $z(G-G(0))/t$. When the word ends with a unique maximum, repeating that maximum multiplies $G$ by $z$, by the $G_{AmBm}$ identity with empty $B$. Wrapping $W$ in $xWy$ for fresh $x<y$ above $W$ multiplies by $z^2$, by the forced boundary after $x$ followed by appending $y$. Consequently any $z^b$ multiplier can be added using $b$ new positions as long as the starting word ends in a unique maximum. Use one optional repetition first, then the required number of wraps.

The word $12$ has $G=z^2+z^3$. Multiply by $z^b$ and append a fresh maximum. The resulting fertility is $2b+5=q$ and its first cut coefficient is
$$
q+\binom{b+3}{2}+\binom{b+4}{2}=q+(b+3)^2=(q^2+6q+1)/4.
$$
Multiply by $z^c$ and append one final maximum. The fertility is exactly
$$
(q^2+6q+1)/4+cq=(qL+1)/4=f.
$$
The seed has length $4+b+c=(q+L)/4$, with each letter used at most twice. The original uniform completion adds at most a factor depending on $k$, up to an additive constant.

The only other possibility is $L=q+2$, giving $f=((q+1)/2)^2$. This is impossible for prime $f$. For general $f$ use the ordinary linear seed for $(q+1)/2$ twice on disjoint alphabets, placing the higher alphabet first, and append a fresh maximum to force multiplication. The length is $O(\sqrt f)$.

In particular a divisor $M\le q\le\sqrt{4f-1}$ suffices for length $O_k(f/M)$.

## Counting the possible exceptions

Take $X$ large and put $N=4f-1$ with $f\in(X/2,X]$. If no divisor of $N$ lies in $[M,\sqrt N]$, then
$$N=aP,\qquad 1\le a<M,\quad P>\sqrt N\text{ prime}.$$
Indeed, each prime factor is either below $M$ or above $\sqrt N$. Multiplying the small ones with multiplicity up to a first product at least $M$ would give a divisor below $M^2\le\sqrt N$. Hence all small ones together give a product below $M$ and the remaining factor is a single large prime.

For all integers $f$ the estimate follows immediately by summing $O(X/(a\log X))$ possible large primes over $a<M$, by the elementary Chebyshev bound or the prime number theorem. For prime $f$ one more logarithm is available because both $P$ and $(aP+1)/4$ must be prime. We include a sieve proof to make uniformity in $a$ explicit.

## Elementary upper-bound sieve

For a fixed $a<M$ put $Y=4X/a$ and $Z=Y^{1/12}$. For each odd prime $r<Z$, prohibit the $\nu(r)$ roots modulo $r$ of $u(au+1)=0$, where $\nu(r)=1$ if $r\mid a$ and $2$ otherwise. Every candidate $u=P$ survives since both large primes exceed $Z$. Write $\mathcal D$ for squarefree $d\le Z$ supported on these primes. Extend $\nu$ multiplicatively, set $g(d)=\nu(d)/d$ and $h(d)=\prod_{r\mid d}g(r)/(1-g(r))$, with empty products one.

For real weights $\lambda_d$ supported on $\mathcal D$ with $\lambda_1=1$, every survivor contributes one to the nonnegative sum
$$
\sum_{1\le u\le Y}\left(\sum_{d\mid u(au+1)}\lambda_d\right)^2
= Y\sum_{d,e}\lambda_d\lambda_e g([d,e])
 +O\!\left(\sum_{d,e}|\lambda_d\lambda_e|\nu([d,e])\right).
$$
This uses the Chinese remainder theorem. The main quadratic form equals
$$
\sum_{l\in\mathcal D}\frac{1}{h(l)}
\left(\sum_{l\mid d}\lambda_d g(d)\right)^2
$$
by $1/g((d,e))=\sum_{l\mid(d,e)}1/h(l)$. Take $J=\sum_{l\in\mathcal D} h(l)$ and impose $\sum_{l\mid d}\lambda_d g(d)=\mu(l)h(l)/J$, where $\mu$ is the Möbius function. Inversion on multiples yields $\lambda_1=1$ and $|\lambda_d|\le 1/g(d)\le d$. Thus the sum is at most $Y/J+O(Z^6)$ since $\nu([d,e])\le de$.

To bound $J$, expand the unrestricted product $\prod_{3\le r<W}(1+h(r))$ over primes $r<W=Z^{1/16}$. Under weights proportional to $h(d)$ on the squarefree divisors of this product's prime support, the average of $\log d$ equals
$$
\sum_{3\le r<W}g(r)\log r
\le2\sum_{r<W}\frac{\log r}{r}\le4\log W.
$$
The final inequality follows by summing $\lfloor n/r\rfloor\log r$ over primes up to $n=\lfloor W\rfloor$, bounded by $\log(n!)$, and using $\lfloor n/r\rfloor\ge n/(2r)$. Hence at least three quarters of the weight has $d\le Z$. For primes not dividing $a$, $1+h(r)=(1-2/r)^{-1}\ge(1-1/r)^{-2}$. For primes dividing $a$ one loses a factor $1-1/r$ in this lower bound. The product over odd primes of $(1-1/r)^{-1}$ dominates the harmonic sum over odd integers below $W$ by expansion. Thus
$$
J\gg \frac{\varphi(a)}a(\log W)^2
\gg \frac{\varphi(a)}a (\log X)^2.
$$
The $O(Z^6)=O(\sqrt Y)$ error is absorbed. We obtain $O(X/(\varphi(a)(\log X)^2))$ candidates for each $a$. Finally,
$$
\sum_{a<M}\frac1{\varphi(a)}
\le (1+\log M)\sum_{d\ge1}\frac{\mu(d)^2}{d\varphi(d)}
=O(\log M)
$$
by expanding $a/\varphi(a)=\sum_{d\mid a}\mu(d)^2/\varphi(d)$ and using convergence of $\prod_r(1+1/(r(r-1)))$. This proves the prime exceptional-set estimate.

The argument is silent on the general case $4p-1$ prime and on cases with a very small complementary factor. The filter counts possible exceptions, not proven lower bounds.

## Reproduction

Run `python3 shifted.py` to check 475 seeds and 82 uniform targets by an independent binary recurrence, or `python3 shifted.py 1031 -k 2 --count` to see one example. The seed for $f=1031$ has length 41 since $4f-1=31\cdot133$. The demonstration uses trial division and a linear-length fallback if this divisor method does not apply. The general cut identities are also given in [the square-root note](../SHORT_HARE.md) and the [uniformization theorem](https://github.com/RudiksChess/stack-sorting-fertility) supplies the final step.

## Mean minimum length

Let $L_k(f)$ be the minimum length of a nonempty $k$-uniform tortoise witness. The estimates of the preceding sections imply the following.

$$
\frac{1}{\pi(X)}\sum_{p\le X}L_k(p)=O_k(X/\log X),
\qquad
\frac{1}{\lfloor X\rfloor}\sum_{1\le f\le X}L_k(f)=O_k(X/\log X).
$$

Indeed choose $f$ uniformly among the integers or among the primes of $(X/2,X]$. Both sets have the expected order of magnitude by the prime number theorem. Write $Y=L_k(f)/(C_k X)$ with $C_k$ sufficiently large to cover the linear upper bound and the implicit constants of the shifted construction. Then $0\le Y\le1$. For $5\le M\le X^{1/4}$,
$$
\Pr(Y>1/M)\ll \log M/\log X.
$$
Integrate $\Pr(Y>u)$ from 0 to 1 to obtain the mean. On $[0,X^{-1/4}]$ use the bound one. On $[X^{-1/4},1/5]$ use $M=1/u$. On $[1/5,1]$ use $M=5$. The integral of $\log(1/u)$ is finite, hence the claim on the dyadic interval. For the full range sum over dyadic intervals above $\sqrt X$, where the logarithm is comparable to $\log X$, and bound all smaller values by $O_k(\sqrt X)$.
