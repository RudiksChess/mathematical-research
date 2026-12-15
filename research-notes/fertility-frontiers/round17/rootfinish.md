# An explicit common-series exponent using simultaneous recovery

**Rudik Rompich · Round seventeen · proof draft for review**

Let $V(y)$ be the [common-series inventory](../round12/frequency.md#1-a-quantitative-supply-of-small-prime-labels). Subject to the preceding proof drafts, the following improves the numerical exponent of [the single-step finish](private.md#6-an-explicit-exponent-at-order-one) to
$$
 V(y)-V(y/2)\ge y^{10^{-13}} \qquad\text{for all sufficiently large real }y. \tag{1}
$$
The cutoff is not estimated. The proof uses the [block inverse](../round15/blocks.md#1-block-theorem) a fixed number of times. All logarithms here are base two.

## 1. Starting bounds

Use the ordinary common-series input in [the private prime construction](private.md#5-the-input-and-an-explicit-consequence) at log parameter $L$, with $\sigma=32/25$. Keep one representative per exact initial record and, as there, thin to log cardinality at most $L$ if needed. The adjusted number of factors there gives log count at most $L/4$. Before descending, log cardinality is at least $0.32L-o(L)$, log degree is $O(\log L)$, and the modular orders are at most half the starting Taylor order. Apply [the prime-power projection](rootadic.md#1-statement) to the fixed order
$$
 K=400000000,\qquad \sqrt K=20000 .
$$
Its bounds (1) give normalized unit records satisfying, for every sufficiently large $L$,
$$
 \log H\le0.271 L,\quad
 \log\deg P\le \frac{201}{8\cdot10^{12}}L,\quad
 \log\#\text{ records}\ge0.289 L .
$$
Indeed the leading coefficients for log count and log cardinality are at most $0.25+400/20000=0.27$ and at least $0.32-600/20000=0.29$ respectively. Thus the initial reciprocal mass is at least $2^{0.018L}$. Common series, positive variance and nonnegative coefficients hold throughout.

## 2. A finite recursion

At order $k$ let $x=2^A$ and $R=2^F$ be positive upper bounds on count and degree. Start with the displayed log bounds on $A,F$. While $k>2$ put $d=\lfloor(k-1)/2\rfloor$, $q=k-d$. Define
$$
 t=\begin{cases}
 \displaystyle\max\left(\frac{k-2d+1}{k-2d}F,\frac{A+k F}{q+1}\right), & d\ge2,\\[5pt]
 \displaystyle\max\left(\frac{k-1}{k-2}F,F+\frac{A}{k}\right), & d=1.
 \end{cases}
 \qquad M=2^{t+\sqrt L}. \tag{2}
$$
Each stage reaches order $q$ with the updates
$$
 F'=\log(6kM),\qquad A'=A+dF'. \tag{3}
$$

For $d\ge2$ use the intervals given by the block inverse. Indeed $k\ge2d+1$ and $t\ge F$,
$$
 (k-2d)t\ge(k-2d+1)F,\qquad (q+1)t\ge A+kF.
$$
The extra $\sqrt L$ in the log exceeds the log of the inverse theorem's constant $\exp(C k^{10})$ for every order used once $L$ is sufficiently large, since $K$ is fixed. Thus each interval has length $\gg_K M$ and the surviving sequences of shifts from one representative per normalized class give distinct normalized records. Every intermediate degree is bounded by $R+d(2M+1)\le 4kM$, so every count ratio is at most $6kM$.

For $d=1$ (orders four and three), use the integer shifts with count ratio in $[M,2M]$, an interval of length $M$ up to rounding for each input. The [single-step inverse](../round12/inverse.md) at output order $k-1$ requires the ratio to be at least
$$
 100\max\{R^{(k-1)/(k-2)}, R x^{1/k}\}.
$$
This follows from (2). Shifts are legal since the initial mean is at most $R$, and the same updates hold. After recovering the padded input through order $k$, one recovers the chosen representative by normalization, then the shift by the count.

At every individual lift keep all shifts giving a unit by the [variance determinant sieve](roots.md#5-applying-the-estimate-to-ordinary-lifts). In every stage $\log M\gg_K L$ and all intermediate log counts and log degrees are $O_K(L)$ by the finite recursion. Thus the sieve allows $\gg_K M/L^2$ choices per input even in the prescribed intervals. Since ratios are at most $6kM$, charging every choice by its reciprocal count retains $\gg_K L^{-2}$ times the incoming mass per lift. Count paths during a block and use its simultaneous injectivity at the end. The number of lifts is fixed as $L\to\infty$, so the total loss in log mass is $O_K(\log L)=o(L)$.

## 3. Exact budget and projection to one coefficient

Divide (2)–(3) by $L$ and take the limit. If $b,r$ denote the limits of $A/L,F/L$, start with $271/1000,201/(8\cdot 10^{12})$ and let $v$ be (2)'s formula for $t$ evaluated at $b,r$. The update is exactly
$$
 (k,b,r)\longmapsto(q,b+dv,v).
$$
Indeed $\sqrt L/L$ and $\log(6k)/L$ vanish, and the maximum is continuous. There are only 29 stages. The [rational calculation](rootfinish.py) gives $r\le b<5\cdot10^{10}$ at order two, with all intermediate bounds in [rootfinish.txt](rootfinish.txt). The last ceiling of $1000b$ is $47296934335367$. This check uses exact rational numbers. Consequently the actual log count and degree bounds at order two are at most $5\cdot10^{10} L$ for all sufficiently large $L$, and the mass is at least $2^{0.018L-o(L)}$.

Thin to mass $S\in[2^{0.017 L},2^{0.017 L}+1]$. Take all final lifts to counts in $(y/2,y]$ with
$$
 y=2^{15\cdot10^{10} L}.
$$
Each shift interval has length $y/(2H)$ up to rounding and the input mean is much smaller. The unit sieve retains at least a constant times $S/L^2$ in mass before merging. At a collision between distinct order-two inputs, the new count divides a nonzero determinant by [the one-order comparison](../round11/projection.md#1-one-fewer-coefficient). Its absolute value has logarithm $O(L)$ since the counts and degrees have such log bounds. Each pair therefore costs at most $2^{o(L)}$ possible counts by the elementary divisor bound, each of weight at most $2/y$. There are at most $2^{5\cdot10^{10}L} S$ inputs, so the total loss from duplicates is at most
$$
 2^{10^{11}L+o(L)} S^2/y=o(1).
$$
The remaining mass exceeds $2^{0.016L}\ge y^{10^{-13}}$. The final ordinary lift supplies the fresh maximum, positive common-series prefix and length constraint. Choosing the free real parameter $L=(\log y)/(15\cdot10^{10})$ proves (1).
