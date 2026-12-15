# How close can the sharp squarefree example get to primes?

This companion argument isolates one analytic input. It uses a quantitative estimate inside a published proof, with a correction to one intermediate bound. Keep it separate from the elementary squarefree result and the prime-row estimates until the analytic input is independently checked.

**Claim conditional on the quantitative estimate below.** The two limsups in [the binary cut theorem](multiplicity.md) still equal $1/4$ when restricted to squarefree $n$ with at most two prime factors. The examples thus consist of primes or products of two distinct primes. This does not separate the two possibilities.

## Input audit

Let $\gamma=1.8345$ and $x=q^\gamma$. The input needed is the existence of
$$
 \gg x/(\varphi(q)\log x)
$$
integers $n\le x$ in each reduced class modulo $q$ with $\Omega(n)\le2$. The statement of [Li, Zhang and Cai, *On the least almost-prime in arithmetic progression*](https://dml.cz/bitstream/handle/10338.dmlcz/151510/CzechMathJ_73-2023-1_9.pdf#page=2) gives a least-value bound. A least-value bound alone would be insufficient here. Instead use their final weighted inequality on [page 187](https://dml.cz/bitstream/handle/10338.dmlcz/151510/CzechMathJ_73-2023-1_9.pdf#page=12). The weight defined on page 180 is at most one, the sieve level has logarithm comparable to $\log x$, and the final bracket is positive. The [numerical replay](sieve.py) of this bracket converges to about 0.0004282583. Numerical quadrature is only a check.

**Issue in (3.2) and a repair.** On [page 180](https://dml.cz/bitstream/handle/10338.dmlcz/151510/CzechMathJ_73-2023-1_9.pdf#page=5) the printed $x^{1/2}$ error in the square-divisor estimate cannot be absorbed as stated for $q=x^{1/\gamma}$, since $1-1/\gamma<1/2$. For these parameters one can count large square divisors in the opposite order. The following supplies the required power saving.

For the notation of that paper let $\varepsilon>0$ be sufficiently small. Then $z=(x^{3/2-7\varepsilon}q^{-7/4})^{5/23}>x^{1/10}$. For primes $z\le p\le x^{1/3}$, $p^2\mid n$, CRT gives at most
$$
 \sum_{z\le p\le x^{1/3}}(x/(qp^2)+1)\ll x/(qz)+x^{1/3}.
$$
For $p>x^{1/3}$ write $n=mp^2$ with $m<x^{1/3}$. For each $m$ coprime to $q$ the congruence $p^2\equiv a/m\bmod q$ has at most $4\cdot2^{\omega(q)}=q^{o(1)}$ roots by CRT, the two-root bound at odd prime powers and the four-root bound at powers of two. Each root contributes at most one integer $p$ since $\sqrt x<q$. This costs $x^{1/3+o(1)}$. Even after multiplying by $x^\varepsilon$ these bounds are $o(x^{1-\varepsilon}/\varphi(q))$. This addresses (3.2) alone. The remaining sieve estimates in the cited proof have not been independently rederived here.

## Deducing the sharp constant

Take the first $r$ primes congruent to one modulo four, with product $A$ and offset $D$ as in [the construction](construction.md). Let $q=A2^j$ where $j$ is least with $q\ge A^{2/\gamma}$. Put $x=q^\gamma$, so $A^2\le x<2^\gamma A^2$. There are $2^{j-1}$ odd classes modulo $q$ above $D\bmod A$. All are reduced. Summing the input over these disjoint classes gives
$$
 \gg x/(\varphi(A)\log x)
$$
integers $n\le x$ with $\Omega(n)\le2$ and $n\equiv D\bmod A$. At most $1+x/(A\log^2 x)$ fall below $x/\log^2 x$. Squares in the progression have roots in at most $2^r$ classes modulo $A$ and each class contributes $O(1)$ candidates since $\sqrt x=O(A)$. Thus the squares also contribute negligibly. In particular $\gg A/\log A$ squarefree candidates survive. For each, $\log n\sim2\log A$ and $r\sim\log A/\log\log A$, giving the lower constant $1/4$ from (2). The upper estimate is [already available for squarefree indices](upper.md).

The remaining question is whether sufficiently many candidates in the required size range can be guaranteed to be prime. A count that permits two prime factors does not establish that.
