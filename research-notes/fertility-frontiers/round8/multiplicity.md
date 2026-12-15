# An exact extremal law for the binary cut condition

For $n\ge2$ let $e(n)=\max_{q\text{ prime}}\nu_q(n)$. Let $\mathcal B_n$ be the tortoise counts of nonempty words $U$ of multiplicity at most two satisfying $H(U)>0$ and $D_H(U)=n$. A tight word of length $n-1$ shows $1\in\mathcal B_n$. The length bound follows already from $D_H(U)\ge(|U|+1)/2$ in [Section 1](upper.md). In particular $\mathcal B_n$ is finite. By completion it lies in the double-occurrence row $\mathcal J_n$. Composite rows themselves are cofinite, so the distinction is essential.

**Proposed theorem.** For every fixed $0\le\theta<1$, with $R(n)=(\log n)^2/\log\log n$,
$$
 \limsup_{\substack{n\to\infty\\ e(n)\le(\log n)^\theta}}
 \frac{\log|\mathcal B_n|}{R(n)}
 =
 \limsup_{\substack{n\to\infty\\ e(n)\le(\log n)^\theta}}
 \frac{\log\max\mathcal B_n}{R(n)}
 =\frac{1}{4(1-\theta)} .
$$
In particular for squarefree $n$ the exact constant is $1/4$. Both lower estimates can be attained along composite integers.

**Upper bound.** The coefficient of $u$ in $G_U^H$ gives $v_q(G_U^H)\le1+\nu_q(n)$, and $H(U)\le n$. Apply [the upper theorem](upper.md) at $N=n$ to every positive value. The cardinality is at most one more than the maximum.

**Choice of repeated factors.** Let $s$ tend to infinity and take the first $s$ primes congruent to one modulo four. Write $P$ for their product, $D_0=\sum_{p\mid P}(P/p)d(p)$, $l=\log P\sim s\log s$. Take $v$ to be the largest power of two at most $l^{\theta/(1-\theta)}$ (so $v=1$ for $\theta=0$). In the [construction](construction.md) use each prime $v$ times. Then
$$
 r=sv,\quad A=P^v,\qquad D=vP^{v-1}D_0.
$$
We seek $n=P^{v-1}m$ with $m\equiv vD_0\bmod P$ squarefree. This class is reduced since $P$ is odd and $(D_0,P)=1$.

**Finding a squarefree residual.** Put $X=P^{v+1}(\log P)^4$. Require also $m\equiv2\bmod4$ to guarantee a composite even in the squarefree case for $n$. By CRT the combined class is reduced modulo $P$ and has exactly one factor two. In $[X,2X]$ it contains $X/(4P)+O(1)$ integers. For each odd prime $q\nmid P$ with $q\le\sqrt{2X}$ the number divisible by $q^2$ is at most $X/(4Pq^2)+1$. The sum of the reciprocal squares is at most $\sum_{j\ge3}j^{-2}<1/2$, and $\sqrt X=o(X/P)$. Hence a squarefree $m$ exists and $(m,P)=1$. This elementary sieve avoids a prime-in-progression hypothesis.

Now $n\equiv D\bmod A$, $\log n\sim2vl$ and
$$
 e(n)=\max(1,v-1)\le(\log n)^\theta ,
$$
since $v^{1-\theta}\le l^\theta$ and $\log n\ge vl$. Furthermore $\log\log n\sim(\log s)/(1-\theta)$, so
$$
 r\sim\frac{\log n}{2(1-\theta)\log\log n}.
$$
Since $D/A=O(vs^2\log s)$ and $\log(n/(8Ar))\sim(\log n)/2$, the counting consequence (2) applies and gives $\log|\mathcal B_n|\ge(1/(4(1-\theta))-o(1))R(n)$. The same holds for the maximum. This proves the stated limsups. The argument makes no assertion about each prescribed composite integer.
