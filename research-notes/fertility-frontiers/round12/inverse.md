# Recovering a parent from a short truncation at large shifts

This refines the [projection argument](../round11/projection.md) when the input polynomials have small exponent ranges. Write $z=(1-u)^{-1}$ and $\mathcal L(F)=z^2(F(z)-F(1))/(z-1)$. Say two series agree to normalized order $k$ if they agree through degree $k$ in $u$ after multiplying one by $z^h$ for some integer $h$. Order two is the triple in the rigidity conjecture.

**Proposed inverse theorem.** Suppose $P,Q$ are polynomials with nonnegative integer coefficients, each supported on an interval of exponents of length at most $R\ge1$. Their counts $b=P(1)$ and $c=Q(1)$ lie in $[1,x]$. Consider two ordinary lifts
$$
 U=\mathcal L(z^sP),\qquad V=\mathcal L(z^tQ)
$$
with nonnegative integral shifts. If they agree to normalized order $k\ge2$ at count $a$, and
$$
 \frac{a}{\max(b,c)}\ \ge\
 100\max\{R^{k/(k-1)},\,R\,x^{1/(k+1)}\}, \tag{1}
$$
then $b=c$, the aligning shift is zero and the padded inputs agree exactly through order $k+1$. No coprimality is required.

In particular for the triple it suffices that the **smaller** of the two count ratios be at least $100\max(R^2,Rx^{1/3})$. This permits a smaller scale than the [general large-shift theorem](rigidity.md#4-recovering-the-parent-count-at-arbitrary-depth) for narrow supports. The bound here requires support control on both sides.

## Proof

Use uniform sampling with multiplicity of the exponents $Z,W$ in the padded polynomials. Order their means as $m=a/b\ge n=a/c$. Each centered variable has absolute value at most $R$. For the first lift, with variance $v$ and third central moment $t_3$ of $Z$, the mean and variance of the output are
$$
 \frac{m+3}{2}+\frac{v}{2m},\qquad
 \frac{m^2-1}{12}+\frac v2+\frac{t_3}{3m}-\frac{v^2}{4m^2}
$$
by the [quartic identity](../round11/projection.md#4-a-quartic-test-at-arbitrary-depth). The final three terms of the variance together have absolute value at most $R^2$ since $v\le R^2$, $|t_3|\le R^3$ and $m\ge100R$. The same applies at $n$. Equality of variances implies $m-n\le 12R^2/n$, using $m+n\ge2n$. The means differ by the aligning integer $h$, so $|h|\le7R^2/n$. In particular
$$
 |W+h-m|\le2R,\qquad |h-m|\ge m/2.
$$

Assume $U\equiv z^hV$ through order $k$. Multiplying by $(z-1)/z^2$ increases the order of agreement by one. Substituting $z=e^v$ preserves it since $u=1-e^{-v}$ has a simple zero. Taking derivatives at zero now gives **for every polynomial $f$ of degree at most $k+1$**
$$
 b\,\mathbb E f(Z)-b f(0)=c\,\mathbb E f(W+h)-c f(h). \tag{2}
$$
The subtracted masses in the lift can thus be tested separately.

Take $f(y)=y(y-m)^k$ to remove the first mass. Both $Z$ and $W+h$ are bounded in absolute value by $2m$, and $b\le c$. Hence
$$
 |h|(m/2)^k\le4m(2R)^k,\qquad
 |h|\le 4^{k+1}R^k/m^{k-1}\le4^{k+1}/100^{k-1}<1 .
$$
So $h=0$. Taking $f(y)=(y-m)^{k+1}$ in (2) then gives
$$
 |b-c|\le 2x(2R/m)^{k+1}<1.
$$
Thus $b=c$. The original lift equation now gives exact agreement of the two padded inputs through order $k+1$, as claimed.

## Either final mode

The same threshold works for $\mathcal L(z^sK^dP)$ and $\mathcal L(z^tK^eQ)$ with $d,e\in\{0,1\}$ and legal shifts, where $K=z-1+z^{-1}$. The conclusion concerns the padded inputs **including the mode factors**. It does not separate those factors.

Here are the details with extra room for signed coefficients. Put $S=R+2\le3R$. Condition (1) implies $n\ge10\max(S^{k/(k-1)},Sx^{1/(k+1)})$. In the doubled mode replace the distribution of $Z$ by the sum of the distributions of $Z-1$ and $Z+1$ minus the distribution of $Z$. Its mass stays one and its total variation is at most three. It has the same mean and third centered moment. The variance becomes $v'=v+2$, bounded by $R^2/4+2\le S^2/4$ via the midpoint bound. In either mode $|t_3|\le S v'$ with $v'=v$ for the ordinary mode. The output formulas follow by linearity of the raw moments.

The variance correction is now in $[0,17S^2/120]$, by $n\ge10S$. Consequently
$$
 m-n\le17S^2/(20n)\le0.085 S,\qquad
 |h|\le (m-n)/2+S^2/(8n)\le0.055 S .
$$
The signed supports in (2) before subtracting the point masses lie within $1.14S$ of $m$, and $|m-h|\ge0.9945m$. Their absolute first moments, weighted by total variation and divided by $c$ after including the factors $b,c$, sum to at most $6(m+1.14S)<7m$. Thus the first test gives
$$
 |h|\le 7m\left(\frac{7S}{6m}\right)^k
 \le 7(7/6)^k/10^{k-1}\le343/360<1 .
$$
With $h=0$ both supports lie within $1.1S$ of $m$. The second test gives $|b-c|\le6x(1.1S/m)^{k+1}<1$. This proves the extension.

**Full recovery at bounded width.** If $k+1\ge2R+2$, the padded inputs now agree as Laurent polynomials. Indeed their supports lie within $R+1$ of their common mean. Divide the difference by its lowest power of $z$ to obtain a polynomial of degree at most $2R+2$ with a zero at one of order at least $k+2$.

For nonempty restricted parents even the mode can now be read off. Each parent starts with equal positive coefficients at $z^2$ and $z^3$, since each legal monomial lift contributes both terms. In $z^{s-d}(z^2-z+1)^dP$ the coefficient one above the lowest is therefore equal to the lowest coefficient if $d=0$, and zero if $d=1$. This determines $d$, then $s$, then $P$. Reversing an earlier lift recovers its input by adding the coefficient of $z^2$ to $(z-1)P/z^2$. A mass-one input identifies the initial step, where $z^sK^d$ determines both parameters directly.

## Consequence for the collision problem

Fix $k\ge2$. Suppose we have $x^{1+\delta-o(1)}$ different normalized order-$(k+1)$ classes of restricted coprime inputs of count at most $x$ and degree $x^{o(1)}$. At
$$
 Y=x^{1+1/(k+1)+\epsilon},\qquad \epsilon>0,
$$
they produce at least $Yx^{\delta-o(1)}$ distinct coprime order-$k$ classes with counts in $(Y/2,Y]$. Indeed take one representative per input class and all $a\equiv D\bmod b$ in this interval coprime to $2N$. These give legal shifts and at least $(Y/b)x^{-o(1)}$ possibilities per representative by [the elementary sieve](../round11/projection.md#1-one-fewer-coefficient). Condition (1) holds uniformly and (2) rules out any duplicate. For $k=2$ this takes order three down to the triple at scale $x^{4/3+\epsilon}$.

This does not give the required supply of distinct classes. It also does not project from order two to order one, where the variance comparison is unavailable. Finally the new polynomials generally have large degrees. One cannot assume a fresh subpower degree bound for the next lift.

## Why a product needs another argument

For a polynomial $P$ of count $b$, let $\kappa_j(P)$ be the $j$-th derivative at zero of $\log(P(e^v)/b)$. Then $b^j\kappa_j(P)$ is integral by expansion of the logarithm, and cumulants add under products. The first two are the mean and variance. Given a product of known pairwise coprime counts $b_i$, its order-$k$ class determines each $\kappa_j(P_i)$ **modulo one** for $1\le j\le k$. Indeed multiply the sum by $(\prod b_i)^j$ and reduce modulo $b_i^j$, then cancel the invertible factor $(\prod_{\ell\ne i}b_\ell)^j$.

This suffices for the mean. For variance it gives only $N_i\bmod b_i^2$, whereas (2) used exact variance. Even with support width $R_i$ the interval $[0,R_i^2/4]$ from the midpoint bound can contain $\lfloor R_i^2/4\rfloor+1$ lifts of one fractional part. This is a limitation of the bound, with no assertion that all these lifts occur. A way of recovering the integer parts, or controlling their joint multiplicity over many factors, would make the short projection relevant to the cost in [the typical-row recursion](typical.md).
