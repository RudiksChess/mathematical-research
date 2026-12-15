# Total prime weight suffices for a typical coefficient

**Rudik Rompich · Round eighteen · proposed proof for review**

For a prime $p$ use all [eligible offsets](../round14/quarter.md) $S_p$. Their witnesses have count $p$, multiplicities at most two, and a fresh final maximum above a nonempty prefix positive under both rules. Write
$$
 B(y)=\sum_{y<p\le2y}|S_p|/p,\qquad
 \eta_- = \liminf_{y\to\infty}\frac{\log(1+B(y))}{\log y}.
$$
We propose the following two statements.

1. Every $0<c<\eta_-/4$ is admissible in the [typical-row theorem](../round17/exceptions.md), including its exceptional bound. A limsup suffices for corresponding dyadic intervals along a sequence.
2. The [two-mode projection](arithmetic.md) and classical zero-density bounds give $\eta_-\ge0.0809/14770$. Consequently one may take **$c=1.36\cdot10^{-6}$**.

Thus for $R(X)=\log^2 X/\log\log X$, outside $O(X\exp(-b\sqrt{\log X\log\log X}))$ integers $m\le X$, $b>0$, the binary subset $\mathcal B_m$ contains $\ge\exp(cR(X))$ distinct values each at least as large, and so does $\mathcal J_m$. Natural logarithms are used in $R$ and in the probability estimates. The construction makes no assertion about a practical cutoff.

## 1. A possibly sparse pool

Choose $4c<\theta<\delta<\eta_-$ and put $t=\log X$, $y=t^{1/\theta}$. By sorting $|S_p|$ into $O(\log y)$ dyadic bins there are $N$ primes in $(y,2y]$ with $H$ selected offsets each and
$$
 NH/y\ge y^\delta,\qquad H\le2y,\qquad N\ge y^\delta/2.
$$
The same holds along the specified good scales in the limsup case. We do not require $N=y^{1-o(1)}$.

Take $0<\lambda<1/2$ and $0<\epsilon<\min(\lambda,1/2-\lambda)$ with $\theta\lambda(1-\lambda-\epsilon)>c$. Use $r=\lfloor\lambda t/\log y\rfloor$, $D=\sqrt{t\log t}$, $Z=X^\epsilon$, $T=e^D$. Use [the same events and centering](../round17/exceptions.md#2-events-and-auxiliary-counts). Thus for an $r$-subset $I$ with product $A_I$ and assigned offsets of binary sum $D_I$ on the joined words, an event at a rough auxiliary $q\in(Z,2Z]$ requires
$$
 m\equiv qD_I+A_I(q^2+6q+1)/4\pmod{qA_I}.
$$
All these moduli are $X^{\lambda+\epsilon+o(1)}$. We detail every place in that proof affected by sparsity.

* $r+D=o(N)$ since $\delta>\theta$. There are enough primes for the subset selection. The expected number of successful pairs in the exact CRT mean is $V\sum_I H^r/A_I$, where $V=\sum_q1/q\gg1/t$. It is at least $V(NH/(2ry))^r$.
* In the second moment, two subsets $I,J$ have selection weights proportional to $1/A_I,1/A_J$ respectively. For $g=(A_I,A_J)>Z^{1/2}$ write $j=|I\cap J|$. The assignment match costs $H^{-j}$. Containment of any $i$ prescribed primes in $J$ has probability at most $(2r/(N-r))^i$ by replacement. Hence the large shared product contributes at most
$$
 O(t^3)\sum_{i\ge\lceil\log Z/(2\log(2y))\rceil}^{r}
 \binom ri\left(\frac{4yr}{(N-r)H}\right)^i .
$$
The sum starts at a fixed positive fraction of $r$ or is empty. Each base including the binomial factor is $O_{\lambda,\epsilon}(r y^{-\delta})\le t^{1-\delta/\theta+o(1)}$. This is a power saving in $X$ after exponentiation.
* The [small shared product proof](../round17/exceptions.md#small-shared-product) needs only the prime sizes, the distinctness of subsets giving distinct products, and the distribution of rough auxiliaries modulo $g$. In particular its shared auxiliary divisor still divides $A_I-A_J$ because there is just one standard offset at each auxiliary. The centered reference moment stays bounded since $g/\varphi(g)\le (1-1/y)^{-r}$.
* Outside the event that $m$ has at least $l=\lceil D\rceil$ pool prime divisors, the centering function is at least $(1-2r/(N-l-r))^l=\exp(-o(D))$. The discarded probability is at most $2\binom Nl y^{-l}\le2(2e/l)^l$ by counting multiples and using $N\le2y$. The CRT rounding, wrapping, and dyadic summation depend only on prime sizes and the displayed margins for $\lambda,\epsilon$.

These changes give the first assertion. A smaller number of primes can be compensated by more offsets per prime for this statistic. Such compensation does not apply to the [near-quarter frequency upper bound](../round14/quarter.md) where the number of distinct small prime divisors is constrained by near equality.

## 2. Selecting the last shift before the prime lift

Use the third row of [the arithmetic budget](arithmetic.md#5-budgets-for-the-descent) with parameter $L$, and write
$$
 y=2^{14770 L},\qquad s_0=0.0809.
$$
Stop at order three. The [exact budget](arithmetic.txt) bounds the log count in bits by $3941L$ and the log degree by $892L$. Retain one representative per normalized record. At the step from three to two the count-ratio interval is $[M,2M]$ with $\log_2 M=(v+o(1))L$, $2204<v<2205$ by that same recursion. Use the actual recursion including its $\sqrt L$ margin. As before the new count $q$ and degree have logarithms below $6150 L$, and the step is injective on the parent and shift by [the single-step inverse](../round12/inverse.md). The added restriction below still leaves a fraction $\gg(\log y)^{-2}$ of shifts for each parent. Hence the loss is $O(\log L)$ bits and the strict mass slack in the budget still applies.

For a parent of count $H$, derivative $D$ and positive variance determinant $N$, shifts $s$ give $q=D+sH$ in an interval containing $M+O(1)$ possible shifts. We have $(D,H)=1$ and $M\ge y^{.14}$ eventually. As in [the modulus selection proof](../round11/sieve.md#choice-of-moduli), exclude prime divisors of $q$ through $(\log y)^4$ and all prime divisors of $N$. The elementary sieve works on this interval regardless of its initial endpoint. Next exclude $q$ having a nontrivial primitive conductor $d\mid q$ with a zero through height $y^\nu$ at distance $w=1-\Re\rho$ from one satisfying
$$
 w\le\frac{\log\log y}{10\log y}\quad (d\le y^\nu),
 \qquad w\le\xi\quad (d>y^\nu).
$$
Take $0<\nu<1/100$ with $6150/14770+\nu<5/12$ and then $0<9\xi<\min(\nu,.14)$. By [Klurman, Mangerel and Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) the two list sizes are $O((\log y)^{.9})$ and $O(y^{9\xi})$ respectively. Each conductor costs at most $M/d+2$ shifts since $(H,d)=1$ if it occurs. In the first list only $d>(\log y)^4$ remain. Thus the additional deletions are $o(M/(\log y)^2)$ uniformly.

Every retained $q$ has $\gg y/(q\log y)$ primes in **each** reduced class in $(y,2y]$. For clarity, the [explicit formula argument](../round11/sieve.md#primes-for-the-selected-moduli) applies with the fixed upper exponent $6150/14770$. The small-conductor bins use the log-free bound at conductor and height $y^\nu$ starting at $\log\log y/(10\log y)$. The remaining bins start at fixed $\xi$ and use only [the classical estimates (1.4) and (1.5)](https://arxiv.org/pdf/2507.08296v2#page=2). Their minimum gives the exponent $(12/5)w$ on $qy^\nu$. The fixed strict inequality above allows a fixed fine partition. The discarded half of the strip and prime powers are negligible since $6150/14770+\nu<1/2$. No smoothness of $q$ is assumed.

## 3. Counting prime offsets without a distribution hypothesis

Thin the selected normalized order-two records to reciprocal mass $S\in[2^{s_0L},2^{s_0L}+1]$. Each has count $q$, actual binary sum $D_q$ with $(q,D_q)=1$ and nonzero determinant $N_q$ of log size $O(L)$. Each prime $p\equiv D_q\pmod q$ in $(y,2y]$ gives an ordinary lift, with a legal shift because $D_q\le q\deg P\le 2^{12300L}$. Remove the $O(1)$ primes dividing $N_q$ per record. The resulting offsets are units with the required positive prefix. Before merging, the total reciprocal mass is $\gg S/\log y$.

Two distinct normalized records cannot have zero cross determinant at a common hit. Equality of the reduced fractions $N_q/q$ first forces equal counts, the hit forces equal residues, and equality of $N_q$ now gives identical normalized records through order two. A nonzero cross determinant can cost only $O(1)$ primes of this size per pair. There are at most $2^{6150L}S$ inputs. Thus the mass lost is
$$
 O(2^{12300L}S^2/y)=o(1).
$$
This proves the claimed bound on $B(y)$ for every sufficiently large real $y$. Part 1 can use it directly. For instance $4(1.36\cdot10^{-6})<0.0809/14770$.

The proof relies on the two-mode alphabet, prime-order survival, private factor recovery, both projections and the inverse estimates. The complex saddle proof and the new rough-auxiliary bootstrap are independent of this deduction. The [finite test](rows.py) checks the sparse-pool identities and the numerical margins only.
