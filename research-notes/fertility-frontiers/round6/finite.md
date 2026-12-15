# A prime factor bound for the difference in minimum cuts

Rudik Rompich · research draft for review · December 2026

Let $H,T$ count distinct preimages of a target word under one pass of
hare and tortoise, respectively. In either pass the output on input
$L m R$ is the output on $L$, then that on $R$, then $m$, using the
first maximum for hare and the last for tortoise. Set both empty counts
to one. The alphabet is totally ordered. Write $\Omega(n)$ for the
number of prime factors with multiplicity, with $\Omega(1)=0$.

**Finite side.** Let the largest letter of $W$ occur exactly $k\ge2$
times. If $H(W)=n>0$ and $\Omega(n)<k$, then
$$
 T(W)\le 2^{(\log_2(2n))^2/4}. \tag{1}
$$
All other multiplicities are unrestricted. In particular the row at
$n$ is finite even on this larger class. The [construction](cofinite.md)
gives the converse inside the smaller class with *every* multiplicity $k$.

## 1. Leading cut data

For $F=H,T$, let $C_j^F(X)$ sum the products of the $F$-counts over
all splits of $X$ into $j+1$ consecutive, possibly empty pieces. Write
$D_F=C_1^F$, $G_X^F=\sum_{j\ge0} C_j^F(X)u^j$ and $z=(1-u)^{-1}$.
Write $v_F(X)$ for the least index with positive coefficient and
$\lambda_F(X)$ for that coefficient. Both exist since we may split
into singletons. The empty series is $z$.

For later use we detail the identities. At a forced boundary $A|B$
between nonempty words, where no positive interval crosses,
$$
 G_{AB}^F=(u/z)G_A^F G_B^F. \tag{2}
$$
Place the separating cut immediately after the last nonempty piece
on the left, suppressing its trailing empties. If $m$ is a fresh
maximum,
$$
 G_{Xm}^F=z(G_X^F-F(X))/u,\quad
 H(Xm^a)=C_a^H(X),\quad T(Xm^a)=D_T(X)\quad(a\ge1). \tag{3}
$$
Removing the last letter of the last nonempty piece opens a binary
cut by the inverse recursion, with the trailing empties counted by
$z$. For hare, all copies of the maximum in an output are terminal
and consecutive. Splitting the input at these $a$ maxima gives exactly
$a+1$ slots below them. For tortoise, a repeated terminal maximum
adds an empty right child.

For tortoise, if $Y=A m$ and $B$ lies strictly below $m$, allowing
earlier copies of $m$ in $A$ and allowing $B$ empty, then
$$
 G_{Y B m}^T=G_Y^T G_B^T. \tag{4}
$$
A piece containing both designated maxima must end at the second.
Its root split is forced immediately after the first, since the right
child must lie below $m$ and the left child must end in its maximum.
Such cuts contribute $G_Y^T T(B)$. Otherwise the first designated
maximum ends its piece, contributing $(u/z)G_Y^T G_{Bm}^T$ in total.
Equation (3) gives (4).

For $X$ below $m$, adjoining $m^a$ changes the two minimum cut counts to
$$
 v_H(Xm^a)=(v_H(X)-a)_+,\qquad
 v_T(Xm^a)=(v_T(X)-1)_+. \tag{5}
$$
When $v_H(X)\ge a$ the leading hare coefficient is unchanged. Indeed,
in a split with $j$ cuts, suppose the first piece meeting the terminal
run contains $c$ maxima and there are $s$ pieces before it. Removing
its maxima creates $s+c+1$ slots for $X$, so $v_H(X)\le s+c\le j+a$.
Equality in the second inequality requires $s=j,c=a$. Conversely the
last $a+1$ slots of each leading split of $X$ collapse to that last
piece with the same total weight by (3). If $v_H(X)<a$, (3) gives
the leading count $C_a^H(X)$ at zero. For nonempty $X$ this is at
least $a+1$, by placing $r=v_H(X)+1\le a$ nonempty positive pieces
in $\binom{a+1}r$ ways. The tortoise statement and preservation of
its leading coefficient when $v_T(X)\ge1$ follow from (3) and (4).

## 2. The invariant and its equality case

For every word, with no multiplicity bounds,
$$
 e(X)=\Omega(\lambda_H(X))+v_T(X)-v_H(X)\ge0. \tag{6}
$$
When $e(X)=0$ there are disjoint subwords (contiguous intervals)
$B_i m_i^{b_i}$, each with $B_i$ nonempty below $m_i$, such that
$$
 v_H(B_i)< b_i,\quad T(B_i)>0,\quad p_i=C_{b_i}^H(B_i)
 \ \text{prime},\qquad
 \lambda_H(X)=\prod_i p_i,\quad \lambda_T(X)=\prod_i T(B_i). \tag{7}
$$
Empty products are one. In particular equality accounts for every
prime factor, including repeated ones.

**Proof.** Induct on length. Empty and constant words have both
leading coefficients one and both orders zero.

* If the last maximum is followed by a nonempty suffix, the boundary
  there is forced for both maps. Equation (2) adds one to both sums
  of orders and multiplies both pairs of leading counts. Hence $e$
  adds. At equality concatenate the two lists.
* For $X=U m^a$ with $U$ nonempty strictly below the maximum, if
  $v_H(U)<a$, the first count is at least $a+1$ and $v_H(X)=0$.
  Thus $e(X)>0$. Otherwise (5) gives
  $e(X)=e(U)+a-\min(1,v_T(U))$. Equality requires $a=1$,
  $v_T(U)\ge1$ and $e(U)=0$. Both leading counts are inherited.
* In the remaining case $X=Y B m^b$ where $Y$ ends in $m$, the
  run is terminal, and $B$ is nonempty strictly below $m$.
  For hare the boundary after $Y$ is forced, since a crossing would
  end below $m$ or contain separated maxima. For tortoise the series
  is $z^{b-1}G_Y^T G_B^T$ by (4). Thus if $v_H(B)\ge b$,
  $e(X)=e(Y)+e(B)+b-1$. Both leading counts are products and equality
  requires equality on both sides. Otherwise put $p=C_b^H(B)\ge b+1$.
  Then
  $$
    e(X)=e(Y)+\Omega(p)+v_T(B)-1.
  $$
  Equality requires $e(Y)=0$, $p$ prime and $T(B)>0$. Append the
  interval $Bm^b$ to the list from $Y$. This proves (6) and (7).

## 3. Quantitative estimates without a multiplicity cap

Put $\delta(U)=\#\text{strict ascents}-\#\text{strict descents}$.
For $T(U)>0$, $N=|U|\ge1$ we use
$$
 0\le d=\delta(U)\le N-1,\qquad T(U)\le N^d. \tag{8}
$$
Here are details of why the [balance proof](../round5/finite.md)
extends. For either map, positive intervals that overlap have positive
union by the [unrestricted overlap proof](../round2/overlap-cut.md).
Maximal positive intervals therefore give a unique minimum split.
Adjacent blocks descend, since at a weak ascent one can attach an
inverse tree of the left block to the first postorder leaf of the
right block, on the side allowing equality (right for hare and left
for tortoise). All ancestor bounds persist.

Inductively $G_U^T$ for a positive word is a polynomial in $z$ of
degree $N+1$ with nonnegative coefficients. The empty and singleton
bases are $z,z^2$. A repeated maximum gives a product by (4), with
balances adding since the descent into a nonempty gap cancels the
final ascent. For $U=Ym$ with $m$ fresh and $Y$ nonempty of zero
tortoise count, the two positive pieces required by (3) must be the
two maximal blocks. Equations (2) and (3) again give a product, and
balances add. A product preserves (8) using the bound $N$ for both
lengths. For positive nonempty $Y$ the lift in (3) sends $z^i$ to
$z^2+\cdots+z^{i+1}$. Evaluation at $z=1$ increases by a factor at
most $N$ and balance increases by one. This proves (8).

For nonempty hare-positive $U$ let $R(U)=|U|-1-\delta(U)/2$ and
$b(U)=D_H(U)-2H(U)$. We claim
$$
 H(U)\ge2^{\delta(U)},\qquad b(U)\ge2^{\delta(U)} R(U). \tag{9}
$$
Induct on length, with constant words immediate. Write $U=Zm^a$
with $Z$ nonempty below $m$, and $l=a+1$. Let $A_1,\ldots,A_r$
be the maximal hare blocks of $Z$, $s=\sum_i\delta(A_i)$ and
$S=\sum_i R(A_i)$. We have $r\le l$, $\delta(U)=s+2-r$ and
$R(U)=S+l-3(2-r)/2$. Write $N_i$ for the hare-weighted count
of splits of $Z$ into $i$ nonempty pieces. By refinement and induction
$$
 N_r=\prod H(A_i)\ge2^s,\quad
 N_{r+1}=\sum_i b(A_i)\prod_{j\ne i} H(A_j)\ge2^s S.
$$
Since $C_j^H(Z)=\sum_i\binom{j+1}i N_i$, (3) yields the first
inequality of (9). In $D_H(U)$ cuts at or before the end of $Z$
give $C_{a+1}^H(Z)$ and cuts after $j$ maxima give $C_j^H(Z)$
for $1\le j\le a$. Subtracting $2C_a^H(Z)$ and summing binomials
gives the coefficient of $N_i$ in $b(U)$ as
$$
 c_i=\binom l{i-1}+\binom l{i+1}-\mathbf1_{i=1}.
$$
Here $c_1=\binom l2\ge2l-3$, $c_i\ge l$ for $2\le i\le l$,
and $c_{l+1}=1$. Thus $c_r+c_{r+1}S\ge2^{2-r}R(U)$.
For $r=1$ this uses $c_2\ge2$. For $r\ge2$ use
$l(2^{r-2}-1)\ge3(r-2)/2$. This proves (9).

## 4. Finishing the bound

Suppose $Z$ is nonempty, $v_H(Z)<a$ and $p=C_a^H(Z)$. Use the
notation for its $r\le a$ maximal blocks above. Put $L=|Z|$.
Keeping the first two terms in the cut sum gives
$$
 p\ge 2^s\left(\binom{a+1}r+\binom{a+1}{r+1} S\right)
 \ge 2^s(L+1-s/2),\qquad s=\delta(Z)+r-1. \tag{10}
$$
Indeed $S=L-r-s/2$ and $\binom{a+1}r\ge a+1\ge r+1$.

There are two uses of (10).

1. For an interval in (7), take $Z=B_i$, $a=b_i$, $d=\delta(Z)$,
   $N=L$. Then $s\ge d\ge0$ and $s\le L-r$, giving $p\ge2^{d-1}N$.
2. If $a\ge2$ and $T(Zm)>0$ for a fresh maximum, take $N=L+1$,
   $d=\delta(Zm)$. When $r\ge2$ we have $s\ge d$, so the same bound
   follows. For $r=1$, $s=d-1$ and both binomials in (10) are at
   least three. Thus $p\ge3\cdot2^{d-1}(L-s/2)\ge2^{d-1}N$.

In either use the corresponding tortoise count $t$ satisfies
$\log_2 t\le d(\log_2(2p)-d)\le(\log_2(2p))^2/4$ by (8).

Now suppose $H(W)=n>1$ and $T(W)>0$. Necessarily $W=Xm^k$ with
$X$ nonempty below $m$, $v_H(X)\le k$ and $v_T(X)\le1$. If
$v_H(X)<k$, use case 2 with $T(W)=T(Xm)$. Otherwise $n=\lambda_H(X)$
and (6) gives
$$
 k-1\le k-v_T(X)\le\Omega(n).
$$
Under $\Omega(n)<k$ this forces $v_T(X)=1$ and $e(X)=0$. Then
$T(W)=\lambda_T(X)$ and (7) applies. Multiply the bounds of case 1
using $(1+x+y)^2\ge(1+x)^2+(1+y)^2$ for $x,y\ge1$ with the base-two
logs of the factors. This proves (1). Finally if $n=1$ and $T(W)>0$,
apply (7) directly to $W$ with empty products, so $T(W)=1$. Zero
tortoise counts satisfy (1) immediately. $\square$
