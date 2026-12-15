# Common-fiber moment ordering for local swaps

Proposed proof for review. Use the notation of [the support proof](support.md). This argument treats a positive integer number $q$ of layers. It proves the following parts of the finite adjacent-order conjecture for
$$
 S_q=\sum_{w:C(w)>0} C(w)^q.
$$

* Every swap of the highest two classes or second and third highest classes favors smaller multiplicity on the higher letter.
* For **any** adjacent pair, when the smaller multiplicity is one, moving that singleton to the higher letter increases $S_q$ weakly.
* More generally, after fixing which positions hold higher letters and their values, the comparison holds with arbitrary multiplicities if the remaining positions form a single interval.

All other multiplicities can be arbitrary. The proof for arbitrary swaps at $q=0$ in [the support proof](support.md) uses different weights. The $q=1$ insertion argument in [the finite order note](../round2/order.md) already gives strict ordering without any restriction.

## Forest enumeration with $q$ layers

Let $c_j(w)$ count ordered forests of exactly $j$ nonempty common-input trees with output $w$, meaning a partition into $j$ nonempty contiguous words, each weighted by its $C$ count. The empty word has just one forest of size zero. Set
$$
 F(w;t)=\sum_{j\ge0}c_j(w)t^j.
$$
With $q$ independent copies of the same target define
$$
 R=\sum_{w} \mathbf x^{\mathrm{content}(w)}\prod_{i=1}^q F(w;t_i),
 \qquad M=\prod_i t_i,\quad B=\prod_i(1+t_i),
$$
where the alphabet in $R$ consists of letters below the adjacent pair under comparison. Define $T=\prod_i T_i$ on the length variables by
$$
 T_i(t_i^j)=t_i^j+2\mathbf1_{j\ge1}t_i^{j-1}+\mathbf1_{j\ge2}t_i^{j-2}.
$$
The first tree containing the maximum absorbs zero, one or two trailing trees as left and right subtrees. One child has two possible placements. This gives $T_i$. The root adds a factor $t_i$ and each subsequent identical letter of the same run either extends the current root run or starts another tree. No larger child structure is possible since no intervening lower letter is present. A maximal run of $s\ge1$ such letters therefore contributes $M B^{s-1}$, in addition to the child operator. This is a bijective enumeration because a tree has a unique input from a given tree shape, run sizes and postorder labels.

Write $D=TR-1$. Using a formal marker $Y$ per maximal run (eventually $Y=yM/(1-yB)$), the first segment before a run can be empty while interior segments must be nonempty. Thus
$$
 R_Y=R\frac{1+Y}{1-YD}.
$$
Put $V=R(1+D)$. Substitute $Y=yM/(1-yB)$ before the second insertion since $T$ acts on the length variables. Define
$$
 Q_s=T(M B^{s-1}V)\quad(s\ge1),\qquad
 J(y)=\sum_{s\ge1} y^{s-1}Q_s.
$$
For products divisible by $M^2$, $T(M^2 P)=B^2 P$. Applying $T$ to
$R_Y=R+YV+Y^2DV/(1-YD)$ gives
$$
 TR_Y-1=D+yJ(y)+\frac{Y^2D B^2 V}{M^2(1-YD)}.
$$
Now define
$$
 E(y)=(1-yB)J(y)(1-YD)+\frac{y D B^2 V}{1-yB}.
$$
This is coefficientwise nonnegative. Its constant term is $Q_1$. At every power $y^s$ with $s\ge1$ the coefficient is
$$
 Q_{s+1}-B Q_s+D(B^{s+1}V-M Q_s).
$$
The first difference is nonnegative because $T(BP)\ge B T(P)$ on nonnegative series. Multiplication by a length variable before truncating the negative powers can only rescue terms. The second difference is nonnegative since $M T(P)\le (B^2/M)P$ by ignoring truncation, applied with $P=MB^{s-1}V$.

Insert the larger adjacent letter $X=xM/(1-xB)$. Then
$$
 R_{Y,X}=
 \frac{R(1+X)(1+Y)}
 {(1-XD)(1-YD)-XY E(y)/M}.
$$
Indeed the denominator is $(1-YD)(1-X(TR_Y-1))$. Expanding gives the particularly useful factorization
$$
 R_{Y,X}=R\sum_{m\ge0} (xyM)^m E(y)^m G_m(x)G_m(y),\quad
 G_m(x)=\frac{1-x(B-M)}{(1-x(B+MD))^{m+1}}.             \tag{1}
$$

## One segment

The $m=0$ term is symmetric. For $m\ge1$, write $P=B+MD$, $Q=M(1+D)$. The coefficients $g_i=[x^i]G_m(x)$ are strongly log-concave coefficientwise. In fact
$$
 g_i=\binom{i+m-1}{m-1}P^i+
 \binom{i+m-1}{m}Q P^{i-1}
$$
with second term absent at zero. For $0\le u<v$ we need $g_{u+1}g_{v-1}\ge g_u g_v$. Factor out the common $P^{u+v}$ formally and write $g_i/P^i=c_i(1+iQ/(mP))$ with $c_i=\binom{i+m-1}{m-1}$. Moving inward increases $c_uc_v$, preserves $u+v$ and increases $uv$. Thus coefficients of $1,Q/P,(Q/P)^2$ all have the desired sign before clearing the denominator. When $u+v=1$ the inequality is equality. This proves the claim purely in nonnegative series.

In (1), fix a monomial $y^s$ in $E(y)^m$. For $a\le b$, the product $g_{a-m}g_{b-m-s}$ is at least $g_{b-m}g_{a-m-s}$ by moving the pair of indices inward, assigning zero to negative indices. Hence $[x^a y^b]R_{Y,X}\ge [x^b y^a]R_{Y,X}$ coefficientwise in all length and lower content variables.

## Embedding in the full word

Fix a target pattern of all letters higher than $X$ and their positions. In each of the $q$ layers the upper nodes form a tree whose external slots are filled by lower trees or empties. A valid upper tree with the given upper postorder can contribute only where its slots occur in the target gaps. If it has $l$ slots in a gap, a lower forest of $j$ nonempty trees can fill them in $\binom lj$ ways. These choices are independent across layers given the segment word. Thus each gap is a copy of the series (1) with its own length variables, using $R_{Y,X}-1$ for a required nonempty gap. Extracting the length counts with the indicated nonnegative weights, summing all upper trees and taking content coefficients counts the target moment. To fix the physical gap lengths as well, mark all letter variables separately by a length variable for that gap and extract its desired total degree. This treats the two letter variables symmetrically.

Consequently the one-segment comparison proves the third assertion and also the first. With no higher class there is just one segment. With one higher class its letters must form a single terminal run for a nonzero common count.

For multiple gaps the singleton assertion still follows. Use the decomposition in (1), each term symmetric except for the nonnegative factor $E(y)^m$. The mandatory-nonempty subtraction affects only the symmetric $m=0$ term, leaving it nonnegative. A nonsymmetric contribution requires at least one factor with $m\ge1$, and a positive power of $y$ from that factor. Such a contribution is divisible by $xy^2$. Therefore none can contribute to $[x^b y]$ and all can only increase $[xy^b]$ for $b>1$. This proves the second assertion.

**Remaining obstacle.** Products of symmetric $G_0$ factors from other gaps can spoil coefficientwise log concavity, since $[x]G_0=Q$, $[x^2]G_0=PQ$ and $P-Q=B-M\ge0$. The local proof alone therefore leaves general adjacent swaps unresolved for integer $q\ge2$.
