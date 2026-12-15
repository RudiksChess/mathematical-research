# Reconstructing continuations by counting sign changes

**Rudik Rompich · proof draft for review**

Use the [restricted histories](../round10/testable.md), $z=(1-u)^{-1}$ and $K=z-1+z^{-1}$. The empty prefix has polynomial $P=1$. A letter $(s,e)$ sends $P$ to
$$
 P_+=\frac{z^2}{z-1}(z^sK^e P-P(1)).
$$
Initial shifts satisfy $s\ge2+e$. At later steps $s=0$ or $s\ge2$ in ordinary mode $e=0$, and $s\ge1$ in doubled mode $e=1$. A normalized record of order $k$ specifies the expansion at one through order $k$ up to multiplication by $z^h$ for an integer $h$. Order two is the triple $(H,D\bmod H,N)$ with $N=2HE-D(D+H)$ for $P=H+Du+Eu^2+\cdots$.

**Results.** The starting prefix is fixed but arbitrary. No unit condition is needed.

* Among $d\ge1$ further letters, the normalized record of order $5d^2-2d+3$ determines the continuation once given the **number** of doubled operations. There are at most $d+1$ continuations without that number. The [previous bound](../round14/long.md) was exponential in $d$.
* For an all-ordinary continuation after a nonempty prefix, the normalized record of order $d$ alone suffices. With prescribed total shift the **exact** coefficients through degree $d-2$ suffice for $d\ge2$. In particular four ordinary letters of given total shift are distinguished by exact $H,D,E$.
* For ordinary letters with equal shift sums and exact agreement through order $k$, distinct paths must have at least $k+1$ changes of sign of the cumulative shift difference. The [ordering estimates](swaps.md) use this condition and a version for mixed modes.

These results do not establish normalized order-two rigidity for all histories. The distinction between exact and normalized coefficients matters.

## 1. Equal doubled counts

A nonzero Laurent polynomial with $v$ changes of sign among its nonzero coefficients, read in exponent order, vanishes at one to order at most $v$. Indeed insert one real root in each gap where the sign changes. A polynomial $f$ of degree $v$ with precisely those roots, with overall sign chosen appropriately, has strictly positive scalar product with the coefficients when evaluated at their exponents. Vanishing through order $v$ would make this scalar product zero by the falling factorial basis.

Let $P_{i,h}$ be the state at time $h$ on path $i=1,2$ beginning at $P$. Write $H_{i,h}=P_{i,h}(1)$, $r=P(1)$, and use $S_{i,h}$ and $l_{i,h}$ for the partial sums of shifts and modes. Assume $l_{1,d}=l_{2,d}=l$. Choose aligning integers $t_i$ and let $q_i=S_{i,d}-t_i$. Consider
$$
 G=(z-1)^{d-1}(1+z)^l(z^{-t_1}P_{1,d}-z^{-t_2}P_{2,d}).
$$
Iterating the lift gives
$$
 G= P z^{2d}(1+z)^l K^l\frac{z^{q_1}-z^{q_2}}{z-1}
 -r\frac{C_1-C_2}{z-1}
 -\sum_{h=2}^d(B_{1,h}-B_{2,h}), \tag{1}
$$
where
$$
 C_i=z^{q_i-S_{i,1}+2d}(1+z)^l K^{l-l_{i,1}},
$$
$$
 B_{i,h}=H_{i,h-1}z^{q_i-S_{i,h}+2d-2(h-1)}
 (z-1)^{h-2}(1+z)^l K^{l-l_{i,h}}.
$$
All terms are Laurent polynomials, including the second since $C_i(1)=2^l$.

Since $(1+z)K=z^2+z^{-1}$, the first term in (1) has a single weak sign and every coefficient has magnitude at most $r2^l$. Indeed $P$ has nonnegative coefficients, and the divided difference of two monomials is zero or a signed interval of ones. Each $C_i$ has nonnegative coefficients of total mass $2^l$. The coefficient at $j$ of $(C_1-C_2)/(z-1)$ is the difference of their coefficient sums through exponent $j$, taken in reverse order. Replace each such cumulative sum by the step function which jumps from zero to $2^l$ at the lowest exponent of $C_i$. This changes it only inside an interval of at most $l+2(l-l_{i,1})$ positions. After replacement the second term is a signed interval of constant magnitude $r2^l$ or zero.

The sum of the first term and this replacement has at most two sign changes. Outside the interval its sign is controlled by the first term, and inside, the second term dominates in absolute value. The remaining corrections occupy at most $2d$ intervals, because each $B_{i,h}$ is supported on at most
$$
 h-1+l+2(l-l_{i,h})
$$
consecutive positions. The same formula covers the step corrections at $h=1$. The total interval length is at most
$$
 2\sum_{h=1}^d (h-1+l+2(d-h))=3d(d-1)+2dl
$$
by counting remaining modes. Changing entries on an interval of length $b$ adds at most $b+1$ sign changes, counting also the two possible transitions to the rest of the list. Thus a nonzero $G$ has at most
$$
 2+3d(d-1)+2dl+2d=3d^2-d+2dl+2
$$
sign changes. Agreement through normalized order $k$ would force vanishing of order at least $k+d$. Consequently $G=0$ if $k\ge3d^2-2d+2dl+3$, in particular at the uniform order in the statement.

Nonempty outputs start at exponent two with equal positive coefficients at two and three. Indeed an ordinary lift of a padded monomial $z^a$ contributes $z^2+\cdots+z^{a+1}$, and a doubled lift moves the last term one position higher, with $a\ge3$ in that case. Therefore $G=0$ gives $t_1=t_2$ and identical output polynomials. Recover $z^sK^eP$ at any step from
$$
 [z^2]P_+ + (z-1)P_+/z^2.
$$
For a nonempty input, the coefficient one above its lowest exponent after padding is the lowest coefficient for $e=0$ and zero for $e=1$, by the two equal input coefficients. For an empty input the recovered expression is either a monomial or has three terms. This determines the mode, then the shift by the lowest exponent, and then the input by division. The fixed prefix and number of steps tell whether an empty input is expected. Repeating proves the claim.

**Counting consequence.** At the uniform order $5d^2-2d+3$, the number of matching pairs through count $Y$ whose shorter remainder after the longest common prefix is at most $d$ is
$$
 O(d^2\log(2Y))\,R(Y),
$$
where $R(Y)=Y^{\alpha+o(1)}$ counts histories by [the growth theorem](../round14/pressure.md). For each opposing history choose one of its $O(\log(2Y))$ prefixes, using doubling of the count at each step. Then sum $j+1$ possibilities over $1\le j\le d$. An empty remainder is impossible for distinct histories of equal count. This gives order 75 for four against any length. In fact the argument even bounds all pairs at an order $O(\log^2 Y)$, but the [projection to residue classes](../round11/projection.md) requires a fixed order to retain a fixed power excess.

## 2. Ordinary continuations

Here the prefix is nonempty, possibly containing doubled steps. Set $F=P/z$ and use coefficients in $z$. An ordinary step of shift $s$ sends $z^j$ in $F$ to $z+\cdots+z^{j+s+1}$. Thus the exponent array evolves by taking tail sums and truncating at the left.

Compare paths of length $d$ with shifts $s_j,t_j$, cumulative sums $S_j,T_j$ and $D_j=S_j-T_j$ (only in this section). We test agreement of $F_d$ and $z^h F'_d$, where primes label the second history. Put $\eta=D_d-h$ and for each integer $v$ set
$$
 f_j(v)=[z^{v+j+S_j}]F_j,\qquad
 g_j(v)=[z^{v+j+T_j+\eta}]F'_j.
$$
At time $d$ these are the aligned arrays with both indices translated by the same amount. The two recurrences are
$$
 f_j(v)=\mathbf1_{v\ge1-j-S_j}\sum_{w\ge v} f_{j-1}(w),\quad
 g_j(v)=\mathbf1_{v\ge1-j-T_j-\eta}\sum_{w\ge v}g_{j-1}(w).
$$

Read nonzero signs of $f_j-g_j$ **from right to left**, compressing repeated consecutive signs. At the first step, in the region above both cutoffs, the tail difference has weak sign $\operatorname{sgn}(\eta)$ since it compares two translates of the same nonnegative input. At every step the portion between the cutoffs has weak sign $\operatorname{sgn}(D_j-\eta)$. At subsequent steps, the common region just takes tail sums of the preceding difference. The sign sequence of these sums is a subsequence of the preceding signs, since a partial sum first reaching a sign or switching to it must have just added an entry of that sign. Truncating keeps this property. The final signs therefore form a subsequence of
$$
 \operatorname{sgn}(\eta),\quad
 \operatorname{sgn}(D_1-\eta),\ldots,\operatorname{sgn}(D_d-\eta),
 \tag{2}
$$
with zeros discarded. Distinct histories give a nonzero aligned difference by the full reversal just proved. Its sign changes number at most $d$, so it cannot vanish through order $d$.

For exact coefficients $h=0$, the final entry in (2) is zero. For prescribed equal shift totals as well, $\eta=0$ and the initial entry also disappears. Only $D_1,\ldots,D_{d-1}$ remain, giving at most $d-2$ sign changes. This proves both ordinary claims and the stated crossing obstruction.
