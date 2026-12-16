# A finite set of labels suffices to test distinct branching

**Rudik Rompich · proof draft**

Use the [spare codes](../upper-new.md) and the pruning convention of the [repeated-sibling estimate](../audit/twins.md), with $B=1024$. Define a pattern on a code by keeping its entire unordered rooted tree of spare vertices, including the small ones. At each vertex keep only the integer
$$
 \min(n,4096),
$$
where $n$ is the exponent of $z$ before applying the local factor $C^j$. Forget the mode, $j$, all counts and all balances. Compare patterns of the original children before deletion. At each retained vertex delete every group of two or more **large children with the same pattern**, subtrees included. Small children play no part in the surviving large tree. Use the earlier choice of representative for the redundant double lift on $z^2$ throughout.

**Claim.** The conclusion of the [repeated-sibling estimate](../audit/twins.md) holds with this deletion rule. For some $\delta>0$ and each fixed $r\ge0$ there exists $c_r>0$ such that offsets admitting any witness with at most $c_r\log p$ remaining branch vertices of branching depth greater than $r$ contribute $O_r(y^{1-\delta})$ to $U(y)$. Branching depth counts branch vertices including the vertex itself along a longest downward path. Thus a change of mode or of the number of ternary joins alone, at arbitrarily many vertices, cannot protect a duplicated branch.

This result depends on the earlier path and balance arguments. The new part is a second moment over pattern classes. In particular there is no assumption that the number of codes in one class is bounded.

## 1. Pairing children

Use $W$ of [the earlier proof](../audit/twins.md#1-a-convergent-sum-over-trees-of-all-depths), with $\lambda=3/4$ and $W(T)\le\lambda^{j-1}\prod W(T_i)$. We prove
$$
 \sum_P\left(\sum_{T:\,\operatorname{pattern}(T)=P} W(T)H(T)^{-7/4}\right)^2
 \le X=3/4. \tag{1}
$$
In an ordered pair of codes sharing a pattern, match the children bijectively by pattern and list the pairs in some order. Every pair of parent codes has at least one such list. Summing over all lists overcounts with nonnegative weights. After restricting the height this costs at most $X^d$ inductively for $d$ children.

For given $d,n,j$ put $m=5d/2+n-j$. In units of the product of child counts the one-lift count is at least $m$, by the [derivative estimate](../audit/capacity.md). With the second mode allowed, $m\ge5/2$ and the two-lift count is at least $3(m-1)$ in the same units. Indeed the input is then a single positive hare block, so $E\ge3D-3H$ as in the [refined estimate](../audit/sharp.md). At $d=0,n=2$ the redundant mode is omitted. Define
$$
 A_{dn}=\sum_j\lambda^{j-1}
 \left(m^{-7/4}+\mathbf 1_{\rm second}\,[3(m-1)]^{-7/4}\right)
$$
with $n\ne1$, $d+\lfloor n/2\rfloor>0$, $j\ge0$, $2j\le d+\lfloor n/2\rfloor$, and second mode allowed only at strict inequality subject to the omission. A forbidden sum is zero. It suffices that
$$
 \sum_{d\ge0} X^d\left(\sum_{n<N} A_{dn}^2+
                 \left(\sum_{n\ge N} A_{dn}\right)^2\right)< X,\qquad N=4096 .
$$
The unsquared sum inside the last square is essential, since the two paddings can be chosen independently.

## 2. Explicit bounds

The [integer calculation](patterns.py) uses scale $10^{13}$ and two integer square roots for the fourth root of the inverse seventh power, rounding upward. For $d<40,n<N$ it includes $j<52$ directly and bounds the remaining sum by $1.36\,\lambda^{51}/(1-\lambda)$. This uses $(5/9)^{7/4}<0.36$ for the relative cost of a second mode. The resulting contribution is below $0.730718$.

Put $C=1.36/(\lambda(1-\lambda))$. Using $m\ge3n/4$, the sum over $n\ge N$ at any $d$ is at most $2C(4/3)(N-1)^{-3/4}$ by integration. Squaring and summing over $d$ costs below $0.005711$. For $d\ge40,n<N$ use $m\ge3d/2$ to bound this part by $NC^2X^{40}/((1-X)60^3)<0.000041$. These bounds prove (1) by induction and monotone passage in height.

## 3. Deletion and the remaining tree

For $1.999\le\sigma\le2$ let $y_P$ sum $W(T)H(T)^{-\sigma}$ over large codes of pattern $P$. The count-two code alone contributes more than $0.15$ on the left of (1). Discard all small codes and use $1024^{2\sigma-7/2}>31$. Then
$$
 \sum_P y_P^2\le(0.75-0.15)/31<0.14^2.
$$
In particular every $y_P<0.14$. For a deleted pattern class of size $k$ the sum over possible multisets is at most $y_P^k$, by allowing arbitrary ordered choices with repetition. Including the empty choice the full cost is at most
$$
 \prod_P (1+y_P^2/(1-y_P))\le e^t,\qquad t=\frac{0.60}{31(1-0.14)}.
$$
Compatibility with retained children can be dropped for this upper bound.

[Sections 3–4 of the earlier proof](../audit/twins.md#3-the-remaining-unary-strings) now apply. Their comparison removing the erased multipliers uses only positivity and the number erased. The unary pressure at exponent two is at most
$$
 0.909(1+4t/(1-t))=1293507/1303000<0.994,
$$
and the same old continuity argument still has slack. At other vertices the constant increases by at most $e^t$. This proves the claim with the existing hypotheses.

Counts alone need not distinguish these patterns, and different counts can share a pattern. The [finite count-based experiment](forks.md) addresses a separate, computable distinction. Neither result controls all unrestricted branching.
