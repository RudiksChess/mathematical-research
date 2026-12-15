# A power saving for seed trees with few doubled maxima

Here is a restriction on attaining the upper constant in the [prime-row bound](../round8/upper.md). It allows unlimited depth and branching, including all stages of the [recursive construction](../round9/recursive.md). The proof counts whole weak cut series and makes no assumption on the arithmetic distribution of the counts.

For a positive hare word $V$ with multiplicities at most two, write $e(V)$ for the number of **nonconstant** canonical nodes with doubled terminal maximum. Constant leaves $mm$ are free. Use $H,D,G$ for hare fertility, binary sum and weak cut series. Set
$$
 \sigma=49/25,\quad \alpha=\sigma-1=24/25,\qquad \lambda=10^{-7}.
$$

**Theorem.** For every distinct series $G$ attained at a spare root, let $e_G$ be the smallest $e(V)$ attaining that series at a spare root. Then
$$
 \sum_G \lambda^{e_G} G(0)^{-\sigma}<2. \tag{1}
$$
In particular the number of series with $H\le P$ and $e\le E$ is at most $2\lambda^{-E}P^{1.96}$. This also bounds the number of distinct records $(H,D\bmod H)$.

**Consequence for near equality.** In the [stability setting](../round8/stability.md) for a sequence of primes $p$, suppose
$$
 \log T=(1/4+o(1))(\log p)^2/\log\log p.
$$
Take the $m\sim(\log p)/(2\log\log p)$ first small prime spares $V_i$ from [the first-spare argument](../round9/seeds.md#conditional-sparsity-of-near-equality), with no strict spare ancestor. If witnesses can be chosen with $\sum_i e(V_i)\le c\log p$, the number of these primes in $[X,2X]$ is at most
$$
 X^{0.98+7c\log 10+o(1)}. \tag{2}
$$
For example $c=1/1000$ gives a power saving. Thus attaining near equality on $X^{1-o(1)}$ primes forces positive-order $\log p$ use of doubled nonconstant nodes within those seeds, apart from a power-saving exceptional set. This statement does not exclude isolated extremizers, nor does it rule out a smaller positive constant on a typical row.

Indeed put $a_i=H(V_i)$, $A=H(W)$ for the reduced word, and $P=\prod_i a_i$. The cited argument gives $P,A=X^{1/2+o(1)}$, distinct primes $a_i$, and $p\equiv (A/a_i)D(V_i)\bmod a_i$. By (1) the number of unordered lists of these series is at most
$$
 2^m\lambda^{-c\log(2X)} X^{\sigma/2+o(1)}/m!.
$$
There are $X^{o(1)}$ choices of $m$ and $A/P$. The congruences determine one class modulo $P$ and hence at most $X^{1/2+o(1)}$ choices of $p$. Stirling gives $m!=X^{1/2+o(1)}$, proving (2).

## 1. Compressed codes

Use the [compressed spare forest](../round9/seeds.md#compressing-full-vertices) with $z=(1-u)^{-1}$ and $K=1+u^2z$. The product of the original child $F=G/z$ series just below a retained vertex is
$$
 B=z^wK^j\prod_{i=1}^d F_i ,
$$
where $i$ ranges over its nearest spare descendants. Here $j$ counts suppressed full nodes of type $(2,3)$ and $w$ counts suppressed full nodes plus lengths of suppressed constant leaves. Child order is irrelevant by the [local formulas](../round8/upper.md#1-local-computations), so we use **multisets** of child codes. A vertex contributes $j+\mathbf 1_{a=2}$ to $e$, where $(a,r)$ is its type.

Call a vertex ordinary if this contribution is zero. Its type is $(1,1)$, and
$$
 G=zS_1\left(z^s\prod_i G_i\right),\qquad s=1+w-d.
$$
Here $S_1$ drops the constant coefficient and lowers powers of $u$ by one. The suppressed nodes are binary joins. Thus $s$ is the sum of length plus one over the suppressed constant leaves, by counting leaves of a full binary tree. It belongs to $\{0,2,3,\ldots\}$, with $s\ge2$ required at $d=0$. Store just $s$ at an ordinary vertex. At every exceptional vertex store its type, $w$ and $j$. The code determines the original series.

For an upper estimate of the sum use a coefficientwise lower series $\widetilde G$ at each vertex. At an ordinary vertex apply its displayed rule to the lower series of its children. At an exceptional vertex use
$$
 \widetilde G=h z^2,\qquad
 h=\max(2,1+w)\prod_i h_i,\qquad h_i=\widetilde G_i(0).
$$
Indeed $H\ge(1+w)\prod_i H_i$ from $[u](z B)$ or $[u^2](z B)$, and $H\ge2\prod_i H_i$ by the spare slots. Every nonempty word has $G\succeq H z^2$ by placing the entire word in one slot. This proves the lower bound by induction. We can therefore sum over the larger formal grammar where all exceptional tuples of the three spare types, $w,j\ge0$ and positive contribution are allowed.

All lower series are polynomials in $z$ with nonnegative coefficients, since $z S_1(z^k)=\sum_{i=2}^{k+1}z^i$ for $k\ge1$. At each vertex let $g=[u]\widetilde G/h$. This is the mean exponent of $z$ after normalization. If $M=\sum_i g_i$, the ordinary rule gives
$$
 h=(M+s)\prod_i h_i,\qquad g\ge (M+s+3)/2. \tag{3}
$$
For the second inequality, a pre-lift exponent $k$ contributes $k$ terms with mean $(k+3)/2$. Use $\mathbb E k^2\ge (\mathbb E k)^2$. Thus $g=2$ at exceptional roots and $g\ge m_*=5/2$ at ordinary roots. Always $h\ge2$.

## 2. Two sums for ordinary roots

Count each code with weight $x=\lambda^e h^{-\sigma}$. At ordinary roots also count a marked weight $x y$ with $y=(m_*/g)^\alpha\le1$. Induct on a bound for the height of the codes. We claim that at every height the ordinary weight is at most $T=3/2$, its marked weight at most $J=.97$, and the exceptional weight at most $.0001$. Start from the empty family. Each individual weight is below $\rho=.26$.

First allow only ordinary children. For $d=0$ the two sums over $s\ge2$ are bounded respectively by
$$
 \sum_{s\ge2}s^{-\sigma}<.685,\qquad
 \sum_{s\ge2}s^{-\sigma}(5/(s+3))^\alpha<.499. \tag{4}
$$
For $d\ge1$ set $m=m_*$ and $M\ge md$. After factoring out $\prod_i x_i$, the ordinary and marked sums over $s$ are bounded by
$$
 L(M)=M^{-\sigma}+\frac{(M+3/2)^{-\alpha}}{\alpha},\qquad
 Q(M)=M^{-\sigma}\left(\frac5{M+3}\right)^\alpha+
 \frac{5^\alpha (M+3/2)^{-2\alpha}}{2\alpha}.
$$
These use (3), bounding the marked factor for $s\ge2$ by $(5/(M+s))^\alpha$, then the midpoint integral bound for convex powers over the half-line from $3/2$.

The following estimates retain one child mark, averaged over the $d$ children:
$$
 L(M)\le .442\,d^{-\alpha}\bar y,\qquad
 Q(M)\le
 \begin{cases}
 .323\,\bar y&d=1,\\
 .440\,d^{-2\alpha}\bar y&d\ge2,
 \end{cases}
 \qquad \bar y=d^{-1}\sum_i y_i. \tag{5}
$$
Indeed $\bar y\ge(md/M)^\alpha$ by convexity. For the first bound, $M^\alpha L(M)=1/M+(M/(M+3/2))^\alpha/\alpha$ has maximum at $m$ or in the limit at infinity, since the derivative times $M^2$ is increasing. For $d=1$, $M^\alpha Q(M)$ decreases on $[m,\infty)$. For the other bound, use $M^{\alpha-1}\le1$ to get
$$
 M^{2\alpha}Q(M)\le\frac{5^\alpha}{\alpha}\left((M+3)^{-\alpha}+\tfrac12(M/(M+3/2))^{2\alpha}\right)
 \le\frac{m^\alpha (3/2)^{1-\alpha}}{\alpha}.
$$
The last step uses concavity and $1/(M+3)+(M/(M+3/2))^2/2\le1/2$, by clearing denominators. Now $(md/M)^{2\alpha}\le\bar y$.

## 3. Summing over multisets

Define $h_0'=1$, $h_d'=h_{d-1}'(T+(d-1)\rho)/d$. The generating function for child multisets is bounded coefficientwise by
$$
 \prod_i(1-x_i t)^{-1}\preceq(1-\rho t)^{-T/\rho}=\sum_d h_d't^d,
$$
by comparing logarithms using $\sum_i x_i^k\le T\rho^{k-1}$. The corresponding weight sum with one average mark $\bar y$ is at most $(J/T)h_d'$ for $d\ge1$. Indeed marking all occurrences multiplies the left series by $\sum_{k\ge1}t^k\sum_i y_i x_i^k\preceq Jt/(1-\rho t)$. The resulting majorant is $J/T$ times $t$ times the derivative of the right series. Divide its degree-$d$ coefficient by $d$.

The two scalar sums satisfy
$$
 \sum_{d\ge1}h_d'd^{-\alpha}/T<1.81,\qquad
 \sum_{d\ge2}h_d'd^{-2\alpha}/T<.34. \tag{6}
$$
For all children together, including exceptional codes, the total multiset weight is below $\exp((1.5+.0001)/(1-.26))<8$. Those containing at least one exceptional child have total weight below $8\cdot .0001$, by choosing one such child then taking any multiset. At an ordinary parent of such a multiset $M\ge2$, so the sum over $s$ costs at most the first sum in (4), and the mark is at most one. Their contribution to either ordinary sum is therefore below $.001$.

Combining (4)–(6) gives the new bounds
$$
 .685+.442 J(1.81)+.001<T,\qquad
 .499+J(.323+.440\cdot .34)+.001<J.
$$
For exceptional parents the sum over types and $j$ costs at most $3\lambda/(1-\lambda)$ and the sum over $w$ at most $2$ by (4). Multiplying by $8$ gives less than $.0001$. This closes the induction. Passing to all finite heights by monotonicity proves (1).

## Arithmetic certificate

Run [entropy.py](entropy.py) with Python 3. It uses integer powers to round each required rational power upwards on the $10^{-10}$ mesh. In (4) it sums through 200 and bounds the tails by the integrals of $s^{-\sigma}$ and $5^\alpha s^{-1-2\alpha}$ from 200. In (6) it sums through 30 then adds $h_{30}'/2$ before dividing by $T$, since the subsequent ratios are below $1/3$. The [output](entropy.txt) verifies all numerical margins used above.
