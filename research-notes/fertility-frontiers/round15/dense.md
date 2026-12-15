# Counting coincidences by the last dense suffix

**Rudik Rompich · Proof draft for review**

The [position comparison](positions.md) reduces any collision of different records to a sequence of **common** shifts, up to the very first. Count differences which vanish impose no unknowns in the moment system. If many remain, the differences themselves determine many of the common shifts, making such paths rare. The number of competitors to be paid for is the number of original inputs, regardless of how large their counts become later.

## 1. One projection

Fix sufficiently large $q$, $b=\lfloor q/5\rfloor$, $1\le D\le q/64$, $d=Db$, $k=q+d$. Assume $L\ge k^{23}$. Take at most $\exp(3L)$ distinct normalized order-$k$ records, with a nonzero representative having nonnegative integral coefficients for each. Assume
$$
 H\le e^L,\qquad \deg P\le R_0,\qquad 1\le R_0,\qquad k\log R_0\le4L.
$$
Use $D$ blocks of $b$ ordinary lifts. In block $j$ use scale
$$
 r_j=(D-j)b,\qquad
 \log M_j=\frac{1000L}{q+r_j}(1+32/q)^j,\qquad 1\le j\le D. \tag{1}
$$
Within each position choose a shift interval as in [the simultaneous matrix construction](matrix.md), of radius $e^{-k^7}M_j$. We add a finite list of nonvanishing requirements in Section 2.

**Proposed estimate.** For these intervals, discard every path whose terminal normalized order-$q$ record agrees with that of another path. The discarded mass is at most $e^{-10L}$ times the **original input mass**, where mass throughout is the sum of reciprocal counts. This bound permits arbitrary additional shift restrictions, including the unit sieve. It counts actual paths before merging. The terminal count and degree satisfy
$$
 \log H_{\rm out}\le 10000 L\log(2k/q),\qquad
 q\log\deg P_{\rm out}\le3000 L. \tag{2}
$$

Indeed $\log M_1\ge1000 L/k\ge k^{20}$, $\log R_0\le (1-16/q)\log M_1$, and $M_j/M_{j-1}\ge M_j^{16/q}$ for $j\ge2$ since $1-1/(1+32/q)\ge16/q$. Thus the [position result](positions.md) applies. At block $j$ the degree is at most $4kM_j$ and each ratio is between $M_j$ and $6k M_j$. The inflation $(1+32/q)^D$ is at most $\exp(32D/q)\le e^{1/2}<2$. As
$$
 \sum_{j=1}^D\frac b{q+r_j}\le b/q+\log(k/q)
$$
by comparison with the integral, these estimates give (2). It remains to prove the mass estimate.

## 2. Additional matrix choices

Consider any suffix of $l$ lifts with $1\le l\le d$, including suffixes starting **inside** a block. Number its shifts $s_1,\ldots,s_l$, use $S_v=\sum_{i=1}^v s_i$, and let $T_i$ be the scale of $s_{i+1}$ for $0\le i<l$. Write
$$
 A_{ji}(S)=\sum_{v=0}^i(-1)^{i-v}\binom iv(S+2i-v)^j .
$$
Call $A_{ji}(S_{i+1})$ the single column at $i$. A pair at $i$ consists of this column and the divided difference of $A_{ji}$ in its argument between $S_{i+1}$ and an alternative sum $\widetilde S_{i+1}$ using the same intervals, interpreted by differentiation when equal.

For a nonempty subset $I\subseteq\{0,\ldots,l-1\}$ with $a=|I|$, use either the single columns, with the top $a$ consecutive rows ending at $q+l$, or the pairs with the top $2a$ consecutive rows ending there. In the paired case require
$$
 2|I\cap\{l-r,\ldots,l-1\}|\le q+r
 \qquad(1\le r\le l). \tag{3}
$$
The intervals can be chosen so all these matrices are invertible uniformly over the shifts. In the single case, writing $i_1<\cdots<i_a$ for the subset,
$$
 |\det|\ge e^{-O(k^5)}
 \prod_{\nu=1}^a T_{i_\nu}^{\,q+l-a+\nu-i_\nu}. \tag{4}
$$

*Verification.* Regard the first column at $i$ as having derivative order $i$ and the second as having order $i+1$. Assign the rows in increasing order to the columns in position order, with the first of each pair first. A single column at $i$ receives row $q+l-|I\cap[i,l)|+1\ge i$. A pair receives rows $j,j+1$ with $j=q+l-2|I\cap[i,l)|+1\ge i$ by (3). For each scale separately, take the reference determinant with just its assigned rows, at the partial sums of the reference increments **within this suffix and block**. The polynomial in these points is nonzero. Maximize the power of the last point first, then the previous point and so on. The assigned single leading coefficient is nonzero, and for a pair it is up to sign $(j)_i(j+1)_i\ne0$, as in [the block proof](blocks.md#2-choosing-the-intervals). These points are independent linear coordinates upon including all intermediate partial sums. This proves nonvanishing as a polynomial in the increments.

There are $\exp(O(k))$ reference determinants, each of degree $O(k^2)$. Include them with the determinants from [matrix.md](matrix.md#1-a-simultaneous-choice-of-intervals) in one grid choice. A common grid denominator $\exp(O(k))$ suffices by polynomial interpolation on the product. Each individual determinant has lower bound $\exp(-O(k^3))$ by clearing denominators. Thus the local inverse norms required for [positions.md](positions.md) are still at most $\exp(O(k^3))$. Even for $k$ separate scale groups the product lower bound is $\exp(-O(k^4))$. These bounds replace the corresponding estimates in the simultaneous tail proof, with no change to its conclusions.

For an actual column of derivative order $v=i$ or $i+1$, the entry in row $j$ vanishes if $j<v$. Otherwise divide it by $T_i^{j-v}$. The result differs from $(-1)^i$ times the reference derivative by at most $\exp(-k^7/2)$, using finite differences as in [the multiscale matrix proof](matrix.md#2-the-matrix-with-several-scales). For the second column first differentiate in the argument and average along the segment of the two sums. Both sums divided by $T_i$ differ from the reference point by at most $ke^{-k^7}+2k M_1^{-16/q}$. The reference points here start over at the beginning of the suffix even if its first block is partial.

Among determinant terms the scale product is maximal on the assigned rows. An inversion between different scales loses a factor at least $M_1^{16/q}$. Terms preserving each scale's assigned set sum after scaling to the product of within-scale determinants. All scaled entries are bounded by $\exp(O(k\log k))$, so the perturbation and all nonmaximal terms are bounded after division by the maximal scale by
$$
 k!\exp(O(k^2\log k))\left(e^{-k^7/2}+M_1^{-16/q}\right).
$$
This is negligible even with the larger grid denominator. This proves the asserted invertibility and (4).

## 3. The common-shift identity

Let a collision have initial representatives $P,P'$. By [positions.md](positions.md) the terminal alignment is zero. The shifts agree from the second onward and the difference $h=s'_1-s_1$ satisfies $|h|\le e^{O(k^5)}R_0$. Start a signed Laurent polynomial at $F_0=P-z^hP'$. For the shifts of the first path put
$$
 B_i=F_i(1),\qquad a_0=(z-1)/z^2,\qquad
 a_0 F_{i+1}=z^{s_{i+1}}F_i-B_i .
$$
From the first step on these are exactly the differences of the two polynomials, and even $B_0$ is the difference of the original counts. The terminal $F_d$ vanishes through order $q$ at one. In any suffix of length $l$, with shifts and cumulative sums indexed locally as in Section 2, multiplication by $a_0^l$ and division by $z^{S_l}$ gives
$$
 F_{d-l}\equiv\sum_{i=0}^{l-1} B_{d-l+i} a_0^i z^{-S_{i+1}}
 \pmod{(z-1)^{q+l+1}} . \tag{5}
$$
Applying $(-z\partial_z)^j$ at one gives precisely the single columns of Section 2 with integer multipliers $B_{d-l+i}$. Call the indices with nonzero multiplier active. There is at least one active index globally for a genuine collision. Otherwise (5) at $l=d$ gives agreement of $P$ and $z^hP'$ through order $k$, forcing the same chosen representative and then $h=0$ by their linear coefficients.

## 4. A sparse pattern is impossible

Suppose every suffix of length $l\ge q$ has fewer than $l/4$ active indices. Use (5) for $l=d$, with $I$ the entire active set, $a=|I|>0$, $i=\min I$ and $r=d-i$. Use the top $a$ rows, the lowest being $m=q+d-a+1$. Then
$$
 m-i=q+r-a+1\ge(q+r)/2.
$$
Indeed if $r\ge q$ the last $r$ indices contain all $a<r/4$ active ones, and otherwise $a\le r$ suffices.

On the left of (5) the row $j$ is bounded by $2e^L\exp(O(k^6))R_0^j$ by the bound on $h$. Cramer's rule with (4) therefore gives
$$
 |B_i|\le e^{L+O(k^6)}R_0^m/T_i^{m-i}.
$$
For the numerator the maximum scale assigns row $m$ to the replacement column since $R_0\le T_i$, and assigns the rest in order, exactly as in [matrix.md](matrix.md#2-the-matrix-with-several-scales). If $i$ belongs to block $j$, then $r_j<r$, so $\log T_i\ge1000 L/(q+r)$. Thus $\log|B_i|\le L+O(k^6)+4L-500L<0$, impossible for a nonzero integer. This argument also covers $d<q$.

## 5. Counting paths with a dense suffix

Otherwise take the shortest suffix of length $l\ge q$ with $a\ge l/4$ active positions and fix its local active set $I$. Then (3) holds. For $r\le q$ use the trivial bound $r$ on the number active. For $q<r<l$ use minimality. When $l>q$, the final $l-1$ positions contain fewer than $(l-1)/4$ active ones, so $a<(l-1)/4+1$, sufficient for $r=l$ as well.

Fix the two input representatives, $h$, and the shifts before the selected suffix. Thus $F_{d-l}$ is fixed, including when $l=d$. We claim that each cumulative sum $S_{i+1}$ at $i\in I$ has at most one possible value among all completions giving the specified collision and active set. Indeed compare two such solutions of (5). Their left sides cancel. At each active position the two single columns with multipliers $B,\widetilde B$ give the column pair with multipliers
$$
 B-\widetilde B,\qquad \widetilde B(S_{i+1}-\widetilde S_{i+1}).
$$
The paired matrix is invertible on the indicated $2a$ rows. Therefore all multipliers vanish, proving the claim because $\widetilde B\ne0$. No nonvanishing hypothesis about the other coefficients is used.

Once the inactive shifts are chosen, these cumulative sums determine all active shifts successively. For each fixed original input of count $H$, every terminal path has weight at most $1/(H\prod_{i=0}^{d-1} T_i)$, using global indices here. Each free shift has at most $2T_i$ choices. The total weight for the given competitor, $h$, suffix length and active set is therefore at most
$$
 H^{-1}2^d \exp\!\left(-\frac{1000aL}{q+l}\right)\le
 H^{-1}2^d e^{-125L}.
$$
Indeed every active shift in this suffix has scale at least $\exp(1000L/(q+l))$. The shifts before the suffix may vary freely in this count because the uniqueness argument holds conditionally on each such prefix.

There are at most $e^{3L}$ competitors, at most $e^{O(k^5)}(2R_0+1)$ values of $h$, and at most $k2^d$ choices of suffix and active set. Their product times $2^d e^{-125L}$ is below $e^{-10L}$ since $k\log R_0\le4L$ and $L\ge k^{23}$. Summing over the original inputs proves the claimed mass estimate.

## 6. Use with the sieve

For unit inputs in the [product family](products.md), the [elementary sieve calculation](terminal.md#3-retaining-reciprocal-mass) applies at every shift, with the bound $\log(2N)=O(L\log(2k/q))$ from (2). The logarithm of the shift interval length is at least $1000L/k-k^7$, so all its CRT rounding estimates remain negligible. The admissible paths before merging have total mass at least
$$
 \exp(-O(k^8+k\log L))
$$
times the input mass, multiplying the retention estimates for at most $k$ steps. This exceeds the discarded fraction by an exponential factor. Consequently one projection preserves reciprocal mass up to $\exp(O(k^8+k\log L))$ and gives distinct order-$q$ records satisfying (2).

## 7. Finite checks

Run [dense.py](dense.py) with Python 3. The [recorded output](dense.txt) checks the combinatorial dichotomy for every nonempty pattern of 15 positions at four choices of final order. For smaller suffixes it checks 502 single and 978 paired determinants by modular elimination, including coincident and different cumulative sums. It also builds 502 signed polynomial examples from (5) with prescribed active sets and verifies every removed mass and the final vanishing. These are diagnostics of the identities, independent of the asymptotic scale and the sieve.

## 8. A limitation of the two estimates

Here is a combinatorial reason for the harmonic cost in (2). Number positions by distance $r=1,\ldots,d$ from the end, so the earliest is $d$. Let $w_r\ge0$ be their nonincreasing log scales in this convention. Fix a desired saving $B>0$. Suppose one insists on certifying **every abstract activity pattern** by at least one of the following numerical tests.

* With $i$ the first active index in chronological order and $m=q+d-a+1$ as in Section 4, require $(m-i)w_{d-i}\ge B$. This uses only the leading scale gain of the single-column estimate.
* In some suffix satisfying the paired row condition (3), require the sum of $w_r$ on active positions in that suffix to be at least $B$. This even allows a different choice of suffix from Section 5.

Then $\sum_{r=1}^d w_r\gg B\log(d/q)$ for $d\ge16q$.

To prove it take $l=4q,16q,64q,\ldots$ through $d$, and for each $l$ use the pattern active exactly at distances $r>3l/4$. For the first test $i=0$, $m=q+3l/4+1\le2l$, so $w_d\ge B/(2l)$ if it passes. Monotonicity gives weight at least $B/8$ in $3l/4<r\le l$. For the second test a suffix of length $v$ with positive active weight has $v-3l/4$ active positions. Even the last inequality of (3) forces $v\le q+3l/2\le 2l$. Its entire active weight is in $3l/4<r\le2l$. These intervals are disjoint for successive choices of $l$, proving the assertion.

For the application $B$ is a constant times $L$. Thus changing the scales alone while retaining both tests as a universal certificate cannot give constant cost in a single projection with unbounded $d/q$. The argument does not show that these patterns arise from competing records. A concrete next problem is to bound the number of pairs able to realize a long terminal run of zeros with the preceding differences almost all nonzero. Indeed $s$ terminal zeros and terminal vanishing through order $q$ imply vanishing through order $q+s$ at the entrance to that run by (5). This gives extra congruences on the prefix which the union bound in Section 5 ignores.
