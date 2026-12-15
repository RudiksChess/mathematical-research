# Recovering shift positions in many blocks

**Rudik Rompich · Proof draft for review**

This uses the local matrices of [blocks.md](blocks.md) and the simultaneous tail estimate of [matrix.md](matrix.md). The important point is to reapply that estimate to the **entire known tail** after identifying each new block. This avoids accumulating approximation errors through many consecutive blocks.

## 1. Statement and matrix requirements

Let $q$ be a sufficiently large integer, $b=\lfloor q/5\rfloor$, $1\le D\le q/64$, $k=q+Db$. Consider $Db$ ordinary lifts in $D$ consecutive blocks of $b$ shifts, numbered chronologically, starting from a nonzero polynomial with nonnegative integral coefficients. Choose
$$
 \log M\ge k^{20},\qquad
 M_1=M,\qquad M_0=M^{1-16/q},\qquad M_j/M_{j-1}\ge M_j^{16/q}\quad(2\le j\le D).
$$
The proof also works for the slightly weaker gaps $M_j/M_{j-1}\ge M_j^{15/q}$, which include $M_j=M^{1+16(j-1)/q}$ when $D=o(q)$. Assume the initial degree is at most $R_0\ge1$ with $\log R_0\le(1-16/q)\log M$, equivalently $R_0\le M_0$. Assume the shifts in block $j$ lie in $[M_j,2M_j]$. The degree at the end of block $j$ is then at most
$$
 R_j=4kM_j\qquad(1\le j\le D)
$$
by the degree increment at most $2M_j+1$. For the matrix estimate with the weaker gaps the only change is to replace the lower bound $M^{16/q}$ for a gap by $M^{15/q}$, which still dominates all determinant errors.

Use the simultaneous tail estimate of [matrix.md](matrix.md) for every suffix of full blocks. For each individual block $j$ assume the shifts divided by $M_j$ lie within $\epsilon=\exp(-k^7)$ of their chosen reference increments, each between $5/4$ and $7/4$. Write $y_i$, $0\le i<b$, for their successive reference partial sums. Use the following two matrices, whose rows test monomials of the displayed degrees and whose columns are derivatives at the indicated points.

1. Rows $0,\ldots,2b+1$, columns of orders $0,1$ at zero and orders $i,i+1$ at $y_i$ for $0\le i<b$.
2. Rows $m,\ldots,m+2b-1$ with $m=\lfloor q/4\rfloor$, columns of orders $i,i+1$ at $y_i$ for $0\le i<b$.

Require inverse row-sum norms at most $\exp(O(k^3))$ with absolute constants. These are nonvanishing conditions of exactly the form in [the interval selection proof](blocks.md#2-choosing-the-intervals). For the second matrix the largest remaining pair of rows always has lower index at least the derivative index. The product of these determinants across all blocks can therefore be included in the simultaneous grid selection. Narrower intervals are allowed.

**Claim.** Suppose two terminal polynomials agree through normalized order $q$. Their aligning shift is zero, all shifts except the very first agree, and the first shifts differ by at most $R_0\exp(O(k^5))$. No count bound is required.

## 2. Information supplied by a known tail

Process blocks from $D$ down to $1$. Suppose the tail strictly after block $j$ has already been recovered in the following sense. The terminal alignment is zero, its shifts except the first are identical, and the difference of its first shifts is at most $R_j\exp(O(k^5))$. Write $Q,Q'$ for the polynomials at the end of block $j$, with counts $H_{\rm out},H'_{\rm out}$. Put $h$ equal to the first shift of the second tail minus the first shift of the first tail.

By the [tail estimate](matrix.md), for $0\le i\le q$ we have
$$
 |(z\partial_z)^i (Q-z^h Q')(1)|
 \le (H_{\rm out}+H'_{\rm out})\exp(O(k^8))
 R_j^i (R_j/M_{j+1})^{q+1-i}. \tag{1}
$$
For $j=D$ there is no tail. Take $h$ to be the given terminal alignment and use the same assertion with zero error. With $W=M_j$, restricting to $i\le q/2$ bounds the error divided by $(H_{\rm out}+H'_{\rm out})W^i$ by
$$
 \exp(O(k^8))W^{-7}. \tag{2}
$$
Indeed $R_j/W=4k$ and $M_{j+1}/W\ge W^{15/q}$. The powers of $4k$ are absorbed by the displayed exponential. All constants are uniform in the choice and length of the tail.

## 3. A local comparison under approximate agreement

Within block $j$ use the notation of [the block calculation](blocks.md#3-location-of-the-two-input-supports), with $W$ in place of its scale. Let $P,P'$ be the block inputs, with degrees at most $R=R_{j-1}$ and counts $H,H'$. Write $H_i,H'_i$ for the counts after $i$ local steps, $S_i,S'_i$ for the corresponding sums of shifts, and put
$$
 \delta=(S_b-h-S'_b)/W,\qquad
 t_i=S_{i+1}/W,\quad t'_i=\delta+S'_{i+1}/W .
$$
First,
$$
 |\delta|\le \exp(O(k^2))(\epsilon+R/W)+\exp(O(k^8))W^{-7}. \tag{3}
$$
To see this, use (2) at indices zero and one. The terminal counts of this block are within a factor two, and $h/W$ differs from the difference of the two output means divided by $W$ by at most $\exp(O(k^8))W^{-7}$. Indeed divide the first moment comparison by $H'_{\rm out} W$ and use the zeroth comparison and the bound $R_j/W=4k$ on the first output's scaled mean. The normalized exponential-series recursion in [blocks.md](blocks.md#3-location-of-the-two-input-supports) bounds the difference of the means divided by $W$ by $\exp(O(k^2))(\epsilon+R/W)$ independently of the counts. The two shift sums divided by $W$ differ by at most $2b\epsilon$, giving (3).

For each monomial $f$ in our two matrices, equation (3) of [blocks.md](blocks.md) now holds with additive error
$$
 (H+H')\exp(O(k^8))W^{-7}. \tag{4}
$$
For clarity, let $a=(z-1)/z^2$ and apply the moment test at coordinate $(S_b-l)/W$ to exponent $l$ in $a^b(Q-z^hQ')$. For original exponent $l$ the multiplier is
$$
 \sum_{v=0}^b(-1)^{b-v}\binom bv
 f\!\left(\frac{S_b-l+2b-v}{W}\right).
$$
As a polynomial in $l/W$ this has degree at most $\deg f-b$ and coefficients bounded by $W^{-b}\exp(O(k\log k))$. Indeed it is an order-$b$ finite difference of mesh $1/W$, given up to sign by $W^{-b}$ times an average of the $b$th derivative. When $\deg f<b$ it vanishes identically. Otherwise $\deg f-b\le\max(b+1,m+b-1)\le q/2$. Apply (2) and use
$$
 H_{\rm out}+H'_{\rm out}\le(H+H')(6kW)^b
$$
by the degree and shift bounds. This proves (4) for the exact finite-difference columns used in the block calculation.

In the first matrix replace the input-side signed measure by the two masses at $0,\delta$, as in that calculation. The error from this replacement is at most $(H+H')\exp(O(k\log k))R/W$. The perturbation bound on the columns is valid by (3), since $R/W\le4kW^{-15/q}$ and $\log M\ge k^{20}$. Hence the inverse norm is at most twice the reference bound. In particular
$$
 |H-H'|+H'|\delta|\le(H+H')\exp(O(k^3))R/W. \tag{5}
$$
Here (4) is negligible compared with $(H+H')R/W$ since $R\ge1$, $W\ge M$. Consequently $H/H'$ lies between $1/2$ and $2$, and $|\delta|\le\exp(O(k^3))R/W$.

Use the second matrix without input columns. Its input-side moments are bounded by
$$
 (H+H')\exp(O(k^4))(R/W)^m
$$
by (5) and the support bound. The error (4) is added separately. As in [the position argument](blocks.md#4-determining-the-positions-and-counts), the unknown for the divided-difference column at index $i$ is $H'_i(t_i-t'_i)/W^i$. Since $H'_i/W^i\ge H'$, the perturbed inverse now yields
$$
 |t_i-t'_i|\le
 \exp(O(k^5))(R/W)^m + \exp(O(k^8))W^{-7}
 \le \exp(O(k^8))W^{-15/4+15/q}<1/W .
$$
The last comparison uses $m\ge q/4-1$ and $\log W\ge k^{20}$. All differences are multiples of $1/W$, hence zero.

At $i=b-1$ this forces $h=0$. Subtraction at consecutive indices gives equality of all shifts in this block except the first. Its first shifts differ by $W|\delta|\le \exp(O(k^3))R$. If there was a later tail then $h=0$ also identifies its previously unknown first shift. Thus the enlarged tail, now starting at block $j$, satisfies exactly the induction hypothesis with $R_{j-1}$ in place of $R_j$. This proves the claim.

No step requires applying (1) to an approximately matched terminal record. Every application starts again from the original exact match through order $q$ and the newly identified shifts. In particular the number of blocks creates no multiplicative loss of usable moment orders.
