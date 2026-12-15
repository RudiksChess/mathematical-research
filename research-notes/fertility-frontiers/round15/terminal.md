# A polynomial loss in the iterated logarithm

**Rudik Rompich · proof draft for review**

Use $n(x)=\log^*x$ with natural logarithms, $R_*(x)=\log^2 x/\log\log x$ and the [unit residue inventory](../round14/growth.md) $W$. Put $\theta=\log_2((3+\sqrt5)/2)$.

**Theorem.** For all sufficiently large $y$,
$$
 \log W(y)\gg\frac{\log y}{n(y)^{\theta}}. \tag{1}
$$
For each fixed $B>0$, apart from $O_B(X/(\log X)^B)$ integers $m\le X$, the double-occurrence row $\mathcal J_m$ contains at least
$$
 \exp\left(c_B\,\frac{R_*(X)}{n(X)^{\theta}}\right) \tag{2}
$$
distinct values each at least this large, for some $c_B>0$. These values already occur in $\mathcal B_m$. In particular (2) holds on a density-one set of primes.

This improves the [round twelve denominator](../round12/typical.md) $2^{n(X)}$ and the [single-step projection](products.md) $\exp(C\sqrt{n(X)})$. The loss still diverges. The argument uses no hypothesis on primes in progressions. It uses the sieve estimate in the earlier construction.

## 1. Input and invariant

Use the output of [Sections 1–3 of products.md](products.md#3-promoting-the-product) at log mass $U$. Set $k_0=C_0 n(U)$. We have mass at least $e^U$ in distinct normalized records of order $k_0$ with count at most $e^{F(U)}$, $U\le F(U)\le A U$ and degree at most $\exp(3F(U)/k_0)$. Mass means a sum of reciprocal counts over records. All records have positive variance, unit linear residue and polynomial representatives with nonnegative coefficients and a common cut series for the two maps. The use of higher orders here is temporary.

At current order $k$ maintain bounds $x=e^L$ on count and $R=e^r$ on degree. Start with $L=F(U)$ and $r=3F(U)/k_0$. While $k\ge5$ use the [block theorem](blocks.md) with
$$
 d=\lfloor(k-1)/2\rfloor,\qquad
 \log M=2r+2L/k+C'k^{10}.
$$
Take $C'>2C+1$ where $C$ is the absolute constant there. Its inverse hypotheses hold because $k-2d\ge1$ gives $2(k-2d)\ge k-2d+1$ and $2(k-d+1)\ge k$. The key point is the cancellation of both input masses in the comparison of positions in Section 4 of that proof. It allows the first two lower bounds on $M$ there to be independent of $x$.

## 2. Updating the order and size

During the block each degree increases by at most $2M+1$, so the degree stays $\le 4kM$. Each count ratio is the shift plus the current mean, hence at most $6kM$. Use the new bounds
$$
 k'=k-d,\qquad r'=\log(6kM),\qquad L'=L+d r'. \tag{3}
$$
Thus $r\le L$ throughout for sufficiently large $U$. Since $d\le k/2$ and $k'\le k/2+1$,
$$
 \begin{pmatrix}L'\\ k'r'\end{pmatrix}\le
 (1+2/k)
 \begin{pmatrix}2&1\\1&1\end{pmatrix}
 \begin{pmatrix}L\\ kr\end{pmatrix}
 +O(k^{11})\begin{pmatrix}1\\1\end{pmatrix}
$$
componentwise. The positive row vector $(\varphi,1)$ with $\varphi=(1+\sqrt5)/2$ is a left eigenvector of this matrix with eigenvalue $\varphi^2$. Put
$$
 \theta=\log_2(\varphi^2)=1.38848\ldots .
$$
The number of blocks is at most $\log_2 k_0+O(1)$ because $k'-2\le(k-2)/2$. The product of the factors $1+2/k$ stays bounded, since the positive quantities $k-2$ grow at least geometrically backwards. The initial potential $\varphi L+k_0 r$ is $O(U)$ and $\sum k^{11}=O(k_0^{11})=o(U)$. Hence all intermediate log counts and log degrees are bounded by $O(U k_0^\theta)$.

## 3. Retaining reciprocal mass

Within each of the prescribed intervals use **all** shifts giving coprime outputs. A current representative has count $h$, linear coefficient $D$ and positive variance invariant $N$ as in [products.md](products.md#1-records-and-two-estimates). It suffices to avoid the one class $s\equiv-D/h\bmod q$ for each prime $q\mid 2N$ outside $h$. Primes dividing $h$ cannot divide the next count by the unit property. In this section use $L$ for the **end-of-block** bound $L'$ in (3). The size estimates imply $\log(2N)=O(L)$ throughout the block.

The shift interval has length at least $J=M\exp(-C k^{10})$. The [elementary Bonferroni sieve](../round11/sieve.md#4-restoration-lemma) gives $\gg J/L^2$ admissible shifts. In detail use primes through $L^4$, truncate at the first odd integer at least $200\log L$, and bound the reciprocal sum over these primes by $2\log L+O(1)$ by including two and every odd integer, and use the same factorial estimate and convergent quadratic error. The density lower bound is $\gg L^{-2}$, the CRT rounding error $\exp(O(\log^2 L))$ is negligible since $\log J\gg L/k\gg\log^2 L$ by (3) and $k\le C_0 n(U)$, and the remaining $O(L)$ primes exclude $O(L(J/L^4+1))$ shifts on a subinterval of length $J$. Thus each operation retains reciprocal mass at least $\exp(-O(k^{10}+\log L))$ times the previous mass, counting paths up to the end of the block. There the inverse theorem ensures all paths are distinct normalized records. The positive-variance, common-series and word hypotheses persist by the ordinary shift and lift formulas.

## 4. Total cost and final projection

The number of shifts is at most $k_0$. By Sections 2–3 the total loss in log mass is $O(k_0^{11}+k_0\log(U k_0))=o(U)$.

At the bounded order left over (at least two), finish by the single-step and determinant procedure of [Section 4 of products.md](products.md#4-projecting-the-remaining-coefficients). Start its recurrence (8) with both bounds equal to the current $L$. There are only boundedly many updates, giving an upper bound $L_*=O(U k_0^{\theta})$, and the mass is still at least $e^{U-o(U)}$ before thinning. One may enlarge $L_*$ to $C_2 U k_0^{\theta}$ with a fixed sufficiently large $C_2$ before the final projection. Its determinant and sieve argument then gives unit records of mass at least $e^{U/3}$ through $e^{4L_*}$ with at most $4C_s$ prime factors per count and inclusion probability at most $e^{-U/3}$ per prime.

Take $U=c\log y/n(y)^{\theta}$ for sufficiently small absolute $c>0$. Then $4L_*\le\log y$ by monotonicity of $n$, giving (1). For (2) take $U=3(B+8C_s+30)\log\log X$. Apply [the outer argument](products.md#5-from-the-inventory-to-prime-rows) with $r=\lfloor\log X/(400L_*)\rfloor$. Its hypotheses are exactly the final mass, prime-factor, inclusion, size and positivity bounds just established. Now $r\log X\gg_B R_*(X)/n(X)^{\theta}$, as claimed. The prime conclusion follows by using $B>1$.

The exponent $\theta$ comes from the cost recurrence for this method. There is no matching lower bound on the loss. Neither the fixed-power assertion for $W$ nor the unconditional quarter follows from (1).
