# Simultaneous recovery of a block of ordinary lifts

**Rudik Rompich · proof draft for review**

The [one-step inverse](../round12/inverse.md) requires a new shift larger than the entire previous support at each use. Here we place many successive shifts on the **same scale**. Comparing two outputs leads to a finite system for the positions and masses of point evaluations and finite differences. Its inverse needs only polynomially many bits of precision in the order parameter.

## 1. Block theorem

Use nonzero polynomials $P$ with nonnegative integral coefficients in $z$, of degree at most $R\ge1$ and count $P(1)\le x$. A normalized record of order $k$ is the truncation at $z=1$ through degree $k$ up to multiplication by $z^h$, $h\in\mathbb Z$. Put
$$
 a=(z-1)/z^2,\quad P_0=P,\quad H_i=P_i(1),\qquad
 aP_{i+1}=z^{s_{i+1}}P_i-H_i.
$$
Assume $d\ge2$, $k\ge 2d+1$. There is an absolute constant $C$ with the following property. Write $B=\exp(C k^{10})$. For any real $M$ satisfying
$$
 M\ge BR,\qquad
 M^{k-2d}>B  R^{k-2d+1},\qquad
 M^{k-d+1}>B x R^k, \tag{1}
$$
one can choose $d$ intervals inside $[M,2M]$, each of length at least $M/B$, for the respective integral shifts. On one representative per normalized input record of order $k$, the resulting **normalized output record of order $k-d$ determines the input and all $d$ shifts**. Neither coprimality nor primality is required.

In particular, when using just these intervals, every pair of different histories in the indicated input family is distinguished by the claimed projection. The intervals depend on $k,d,M$ and can be chosen before any parent is given.

## 2. Choosing the intervals

Write $S_j=\sum_{v=1}^j s_v$. Choose reference points
$$
 0=y_{-1}<y_0<\cdots<y_{d-1},\qquad 5/4<y_i-y_{i-1}<7/4 .
$$
Use the following square matrices, with rows corresponding to monomials $f(t)=t^j$ and columns evaluating the indicated derivatives of $f$.

1. Rows $0,\ldots,2d+1$, two columns of orders $0,1$ at zero and columns of orders $i,i+1$ at $y_i$ for $0\le i<d$.
2. Rows $k-2d+1,\ldots,k$, columns of orders $i,i+1$ at $y_i$.
3. For every $0\le r<d$, rows $k-d+1+r,\ldots,k$, one column of order $i$ at $y_i$ for $r\le i<d$.

All these determinants are nonzero polynomials in the $y_i$. For the first expand at zero, removing the first two rows. In the remaining matrices maximize the power of the last variable, then of the penultimate variable, and so on. Each point receives the largest remaining row, or the two largest remaining rows in the paired case. The coefficient at a pair of rows $j,j+1$ is, up to sign,
$$
 (j)_i(j+1)_i\big((j+1-i)-(j-i)\big)\ne0,
$$
where $(j)_i$ is the falling factorial. The assigned $j$ is always at least $i$. Thus the product of the determinants is nonzero, also in the increment variables.

Here and below the notation $\exp(O(k^b))$ has absolute constants. The product has total degree $O(k^3)$. A grid of more than this many rational points in $(5/4,7/4)$ per increment, of common denominator $O(k^4)$, supplies simultaneous nonvanishing by iterated univariate interpolation. Each matrix determinant then has denominator at most $\exp(O(k^2\log k))$ and each entry is at most $\exp(O(k\log k))$ in absolute value. By cofactors all inverse row-sum norms are at most $\exp(O(k^2\log k))$. Allow each shift divided by $M$ to differ from the chosen increment by at most $\epsilon=\exp(-C_1 k^6)$ for a sufficiently large absolute $C_1$. We take $C$ sufficiently large after $C_1$.

## 3. Location of the two input supports

Compare two histories in the intervals, using primes on symbols for the second history. Suppose the terminal records agree, so $P_d$ and $z^h P'_d$ agree through order $k-d$. In particular
$$
 h=\frac{(\partial_z P_d)(1)}{H_d}-\frac{(\partial_z P'_d)(1)}{H'_d}
$$
where primes label the second history. Put
$$
 \delta=(S_d-h-S'_d)/M,\qquad
 t_i=S_{i+1}/M,\qquad t'_i=\delta+S'_{i+1}/M .
$$
First we need the rough bound
$$
 |\delta|\le\exp(O(k^2))(\epsilon+R/M). \tag{2}
$$
Indeed set $B_i(v)=P_i(e^{v/M})/(H_0 M^i)$. Then
$$
 B_{i+1}(v)=\frac{(v/M)e^{2v/M}}{e^{v/M}-1}
 \frac{e^{s_{i+1}v/M}B_i(v)-B_i(0)}{v}.
$$
The prefactor is analytic and uniformly bounded on $|v|\le1$ for $M\ge1$, and its individual Taylor coefficients are bounded by an absolute constant. The two initial series differ through degree $d+1$ by $O(R/M)$ per coefficient since their constants are one. The exponential factors have uniformly bounded coefficients differing by $O(\epsilon)$ each, by the mean value theorem. On the maximum coefficient norm, reducing the truncation by one each time, one update has norm $O((k+2)^2)$ and its change at fixed input has operator norm $O((k+2)^2\epsilon)$. Iteration bounds the differences through degree one by $\exp(O(k^2))(\epsilon+R/M)$, and the coefficients themselves by $\exp(O(k^2))$. Each constant $B_i(0)$ is at least one, since $H_{i+1}/H_i\ge s_{i+1}\ge M$. The normalized linear coefficients give the two terminal means divided by $M$, proving (2).

Here is the exact system. Multiplying the terminal agreement by $a^d$ gives agreement through order $k$. Iterate the lift and use the coordinate $(S_d-j)/M$ for a monomial $z^j$ of the expanded identity. Agreement through order $k$ is equality of moments against all polynomials $f$ of degree at most $k$, by the falling factorial basis, also for Laurent polynomials. Put
$$
 L_i(t)f=M^i\sum_{b=0}^i(-1)^{i-b}\binom ib f(t+(2i-b)/M),
 \qquad c_i=H_i/M^i,\quad c'_i=H'_i/M^i .
$$
For a random exponent $J$ drawn from the coefficients of $P$ divided by $H_0$, and $J'$ defined likewise, the equality reads
$$
 H_0\mathbb E f(-J/M)-H'_0\mathbb E f(\delta-J'/M)
 =\sum_{i=0}^{d-1}\big(c_i L_i(t_i)f-c'_i L_i(t'_i)f\big). \tag{3}
$$
Indeed the $i$th removed term of $a^dP_d$ is $H_i a^i z^{S_d-S_{i+1}}$. The choice of sign for $\delta$ follows by translating the entire second identity by $h$.

For each paired term use the columns $L_i(t_i)$ and the divided difference between $t_i,t'_i$ (the derivative when they coincide). Their multipliers are $c_i-c'_i$ and $c'_i(t_i-t'_i)$. The two columns equal the reference derivatives of orders $i,i+1$ up to a common sign $(-1)^i$ and entrywise errors
$$
 \exp(O(k\log k))\big(k\epsilon+|\delta|+k/M\big).
$$
In fact $L_i(t)f$ is $(-1)^i$ times an average of $f^{(i)}$ within distance $2i/M$ of $t$, by $i$ applications of the fundamental theorem of calculus. Differentiation in $t$ gives the next derivative, and all required derivatives of monomials are bounded by $\exp(O(k\log k))$ on $[-1,3k]$.

Use the first matrix of Section 2, replacing the input-side terms by
$$
 (H_0-H'_0) f(0)-H'_0\delta\frac{f(\delta)-f(0)}{\delta}
$$
with the continuous interpretation at zero. This creates an error at most $(H_0+H'_0)\exp(O(k\log k))R/M$ in each row. Regard the two displayed multipliers as additional unknowns, even though some entries are related. The input columns differ from the reference by at most $\exp(O(k\log k))|\delta|$. By (2) and the choice of constants, all the matrix perturbations above multiply the reference inverse to a matrix of norm less than $1/2$. The perturbed inverses therefore have at most twice the stated norm. In particular
$$
 |H'_0\delta|\le (H_0+H'_0)\exp(O(k^3))R/M .
$$
Using the reverse comparison as well gives the same estimate for $H_0\delta$. Consequently
$$
 |\delta|\le \exp(O(k^3))R/M . \tag{4}
$$

## 4. Determining the positions and counts

Now use the second matrix, without input columns. On its rows the left side of (3) is at most
$$
 E_m=(H_0+H'_0)\exp(O(k^4))(R/M)^m,\qquad m=k-2d+1,
$$
by (4). The inverse bound gives $|c'_i(t_i-t'_i)|\le (H_0+H'_0)\exp(O(k^5))(R/M)^m$ for every $i$. Reversing the comparison gives the same bound with $c_i$. Since $c'_i\ge H'_0$ and $c_i\ge H_0$, the sum of those two estimates cancels the initial mass. Thus $|t_i-t'_i|\le\exp(O(k^5))(R/M)^m$ and the middle condition of (1) makes each difference smaller than $1/M$. The positions are multiples of $1/M$, so they coincide exactly. At $i=d-1$ this forces $h=0$, and by subtraction $s_i=s'_i$ for $2\le i\le d$.

Use the third matrices successively. Suppose $H_i=H'_i$ is known for $i<r$. The square system with indices $r,\ldots,d-1$ now has just the single columns $L_i(t_i)$. Its right side from the input supports has size $E_{k-d+1+r}$, and its inverse again has norm at most $\exp(O(k^3))$. Thus
$$
 |H_r-H'_r|\le x\exp(O(k^5)) R^{k-d+1+r}/M^{k-d+1}<1
$$
by the last condition in (1). This proves equality successively for all integer counts $H_0,\ldots,H_{d-1}$.

Finally the exact expansion of $a^dP_d$ cancels all the removed terms with their counterparts. It leaves $z^{s_1}P\equiv z^{s'_1}P'_0$ through order $k$ after removing common shifts. The inputs are in the same normalized class, hence are the same chosen representative. Equality through the linear term then gives $s_1=s'_1$. This proves the block theorem.

The argument relies on the prescribed intervals. It gives no such recovery for arbitrary shifts, in particular for the bounded random letters of [Round 14](../round14/orders.md).
