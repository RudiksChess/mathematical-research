# Three tests on the original shift interval

**Rudik Rompich · Round eighteen · proof draft for review**

Use the [common-root test](../round16/barrier.md#2-a-test-that-would-bypass-both-charges). Take $k\ge3$, $d=k-2$ and $J=\lfloor\exp(\sqrt U)\rfloor$. For two input polynomials distinct through order $k$, let $F_0$ be their difference. With $z=(1-u)^{-1}$ put
$$
 B_i=F_i(1),\qquad F_{i+1}=z(z^{s_{i+1}}F_i-B_i)/u.
$$
Evaluation at one is in the $z$ variable. A hit means $F_d$ vanishes through order two at one. This is equivalent to vanishing of the three consecutive test counts, independently of the shifts in the last two tests.

Two bounds below apply at the **original** scale. The first improves the [one-count exclusion](../round17/grid.md#6-why-the-same-grid-cannot-be-extracted-from-the-actual-products) from $J^{1-\epsilon}$ to $J^{3-\epsilon}$. The second bounds the probability of any common root for each pair with at least three nonzero intermediate differences by $J^{-2+o(1)}$.

## 1. The first three unequal coefficients

Suppose the two products are $AP,AQ$, with nonnegative integer coefficients, and put $B=\max(P(1),Q(1))$. Write $j$ for the first nonzero index of $F_0$ in $u$. For arbitrary integer shifts in $[J,3J]$, a hit requires
$$
 j<d,\qquad B\ge J^{3-o(1)}
$$
when $k=C_0\log^* U$ and the larger full degree $R$ has $\log(2+R)=O((\log U)^4)$. One can take $A=1$. More precisely for $0\le a\le2$,
$$
 |[u^{j+a}]F_0|\le A(1)B J^{a-3+o(1)}. \tag{1}
$$
The bound depends only on the degree and order restrictions, uniformly over the shifts.

**Proof.** The lift matrix in $u$ is multiplication by $z^s$, deletion of the constant and downward shift by one place, then multiplication by $z$. Multiplication by $z$ is the triangular matrix of ones on and below the diagonal. Every minor is zero or one by subtracting successive rows. Deletion and shift also have nonnegative minors, so the entire matrix has nonnegative minors by Cauchy–Binet. Only coefficients through index $k$ are used.

Let $M$ have rows $0,1,2$ after $d$ lifts and columns $0,\ldots,k$ at input. For $j\le d$, the minor on columns $j,j+1,j+2$ is at least
$$
 \binom{J}{3}^{d-j}. \tag{2}
$$
Indeed for $j$ steps choose the minor moving the triple down one position, of determinant one. In each later lift use the first three columns and rows. In the $s$ factors of multiplication by $z$, move the indices $0,1,2$ to $1,2,3$ by advancing index two, then one, then zero in three separately chosen factors. Each chosen minor has determinant one. The deletion and the final multiplication give the desired output minor. This proves (2). If $j\ge d$, the columns $d,d+1,d+2$ form a triangular matrix with diagonal one so there is no hit.

The entry $M_{il}$ vanishes if $l>d+i$, and otherwise is at most $\exp(O(k))J^{d+i-l}$. Indeed each path has total upward displacement $d+i-l$ across $2d$ multiplications by powers of $z$. There are at most $2^{O(k)}$ weak compositions and $[u^h]z^s=\binom{s+h-1}h\le (3J)^h$ for $s\le3J$. Normalize the entry by multiplying by $J^{l-d-i}$. The normalized three-column minor is bounded below by $\exp(-O(k))$ by (2), so its inverse has entries $\exp(O(k))$ in absolute value. The unknowns are now $J^{-l}[u^l]F_0$. The remaining columns start at $j+3$, and all coefficients through order $k$ are bounded by $2 A(1)B(R+k)^k$. This proves (1) since $k\log(R+k)=o(\log J)$. At index $j$ the first difference is a nonzero integer multiple of $A(1)$ because $A(1)>0$, giving the lower bound on $B$.

## 2. Counting shift tuples for a fixed difference

Call $i\in\{0,\ldots,d-1\}$ active when $B_i\ne0$. For any **fixed** pair of distinct input records, take the original independent uniform integers $c_i\in[J,2J]$ and put $s_i=c_i+t$. For $h=1,2,3$ we have
$$
 \Pr_c(\exists\ t\in[1,J]\cap\mathbb Z\text{ giving a hit with at least }h\text{ active indices})
 \le J\binom dh(14d)^h (J+1)^{d-h}/(J+1)^d . \tag{3}
$$
Take the bound as zero if $h>d$. Thus for $h=2,3$ this is $J^{1-h+o(1)}$ at the original parameters. No count or degree bound is required in (3). There must be at least one active index by reversing the lifts. The bound is useful even on families which do not satisfy the degree condition in (1).

To prove this use $S_i=s_1+\cdots+s_{i+1}$ for $0\le i<d$ and $a=(z-1)/z^2$. Reversing the lifts at a hit gives
$$
 F_0\equiv\sum_{i=0}^{d-1} B_i a^i z^{-S_i}\pmod{(z-1)^{k+1}}. \tag{4}
$$
This is the [suffix identity](../round15/dense.md#3-the-common-shift-identity). The next observation makes the needed columns invertible on simple intervals, without a generic choice of reference shifts.

For $0\le j\le k$ apply to (4) the functional taking $z^{-x}$ to $\binom{x}j$ (take the coefficient after substituting $z=(1+w)^{-1}$). Since $a=-w(1+w)$, the column at $i$ is, up to $(-1)^i$,
$$
 C_i(S_i+i)_j=\binom{S_i+i}{j-i}.
$$
If two sums $S_i<S'_i$ occur, the divided difference of their columns is the average of $C_{i+1}(r)$ for $S_i+i\le r<S'_i+i$ by Pascal's identity.

**Integer matrix lemma.** Keep a single column $C_i(x_i)$ at every $0\le i<d$. At $h$ chosen indices also include $C_{i+1}(y_i)$ immediately after it. Suppose the nonnegative integer arguments within each group are nondecreasing, and between groups the arguments increase strictly. The determinant on rows $0,\ldots,d+h-1$ is positive.

Indeed the columns are the vectors $(I+N)^x e_i$ where $N$ shifts a standard basis vector up one index, with truncation at the last row. Every minor of $I+N$ is nonnegative by bidiagonality. Factor out the common initial power (determinant one), and expand down the first column $e_0$. Equivalently, build the exterior product from right to left. Start with the last group at its initial argument. In a double group the second vector is $(I+N)^{y_i-x_i} e_{i+1}$, and we take its $e_{i+1}$ term. Between groups transport the existing wedge by $(I+N)$ for each unit difference of arguments. Prepending $e_i$ or $e_{i+1}$ creates no negative signs, since all later vectors start at index at least $i+1$. For a single group retain the current index set, and for a double group with later columns shift all later indices up by one in a single step between $y_i$ and $x_{i+1}$. This minor has determinant one. Inductively the suffix starting with group $i$ then has a positive coefficient on the consecutive indices starting at $i$ with length equal to its number of columns. They fit in the truncation since the preceding groups have at least $i$ columns. This proves the lemma. Multilinearity also permits averages of the second column over the indicated interval, including the singleton $C_{i+1}(x_i)$ for coincident sums.

Fix $t$ and designate $h$ active positions. Count possible subsequences of undesignated cumulative sums. If their successive gaps in the index sequence starting at $-1$ are $g_1,\ldots,g_{d-h}$, each sum increment has at most $g_i J+1$ choices. Since $g_i\le 2^{g_i-1}$ and $\sum(g_i-1)\le h$, the product is at most $2^h(J+1)^{d-h}$. We absorb this factor into the box count below.

Partition each designated sum range $[0,3dJ]$ into intervals of length $J/2$, at most $6d+1$ choices per sum. In a common box two solutions have windows at neighboring indices separated strictly since the sums increase by at least $J+1$ and the two values at each index differ by at most $J/2$. Use the smaller argument at each index for its first column. Subtract the two identities (4). Their difference is a linear combination of the single columns and the $h$ divided differences. The integer matrix lemma applies since $d+h-1\le k$. At a changed sum its divided difference has nonzero coefficient, namely the change of sum times a nonzero signed active count. This contradicts independence. All sums are therefore fixed, hence also all shifts.

The count above gives $\binom dh(6d+1)^h 2^h(J+1)^{d-h}$ possibilities per $t$. A union bound over $t$ proves (3).

## 3. What is left

The original test asks for an expected number at most $N e^{U/2}$ on a family of $N\ge B_0 e^{U-o(U)}$ records of count in $(B_0,2B_0]$. Even $J^{-2}$ saves only $e^{-2\sqrt U}$ per pair. The missing input is a strong bound on how many actual product differences can satisfy (4), including those with only one or two active positions. The [finite checks](roots.py) verify the two matrix arguments and enumerate small shift tuples. They do not estimate that large family.

## 4. A stronger exclusion for few active indices

Under the hypotheses of Section 1, suppose a hit has exactly $H$ active indices, and list them as $i_1<\cdots<i_H$. Set $q=k-H+1$. Then
$$
 |[u^r]F_0|\le A(1)B\,J^{r-q+o(1)}\qquad(0\le r<q),
 \qquad
 B\ge J^{k-H+1-j-o(1)}. \tag{5}
$$
Indeed $i_1=j$ by the lowest term of (4). In particular $k-H+1-j=3+(d-j-H)$, giving one more power of $J$ for every inactive index from $j$ onwards. For just one active index the lower bound is $J^{k-j-o(1)}$. These are uniform large-$U$ statements at the original order and degree scales.

**Proof.** In the coordinates of Section 2, $w=-u$ exactly. Put $x_a=S_{i_a}+i_a$, and keep the last $H$ rows $r_b=k-H+b$ for $1\le b\le H$ of (4). The unsigned matrix of the active columns is
$$
 T_{ba}=\binom{x_a}{r_b-i_a},
$$
with a negative lower index meaning zero. Write $D=\sum_{a=1}^H(r_a-i_a)$. We have $r_a-i_a\ge3$ since $i_a\le d-H+a-1$, and $D\le k^2$. I claim
$$
 \det T\ge\binom JD .
$$
Use the same bidiagonal matrix $I+N$ as in Section 2, now on indices $0,\ldots,k$. Form the wedge of the active columns in increasing order of index by starting with $e_{i_H}$. For $a=H-1,\ldots,1$ transport by $(I+N)^{x_{a+1}-x_a}$ and prepend $e_{i_a}$. Finally transport by $(I+N)^{x_1}$. Each transport has nonnegative minors, and each prepended vector has smaller index than every index then present. Thus all exterior coefficients are nonnegative. Immediately before the final transport the original index set $(i_1,\ldots,i_H)$ has coefficient at least one by keeping every index fixed.

In the final transport $x_1\ge J$. Choose $D$ distinct steps among the first $J$ and use them first to move $i_H$ one unit at a time to $r_H$, then $i_{H-1}$ to $r_{H-1}$, continuing down to $i_1$. All indices stay strictly ordered, and every selected one-unit move and every stationary step has minor one. Distinct choices give distinct terms in the iterated Cauchy–Binet expansion of the coefficient on $(r_1,\ldots,r_H)$. This proves the claim.

Normalize each entry by multiplying by $J^{i_a-r_b}$. The normalized determinant is at least $J^{-D}\binom JD\ge (2D)^{-D}$ for $J\ge2D$. Every normalized entry has absolute value at most $(4k)^k$ since $x_a\le4kJ$. Cofactors therefore bound the entries of the inverse by $\exp(O(k^2\log k))$. The unknowns after row scaling by $J^{-r_b}$ are $(-1)^{i_a} B_{i_a}J^{-i_a}$. By Section 1 the scaled right sides have magnitude at most $2A(1)B(R+k)^k J^{-q}$. Since $k^2\log k+k\log(R+k)=o(\log J)$, all scaled unknowns are bounded by $A(1)B J^{-q+o(1)}$. Substitution in any earlier row, with the same entry bound after scaling, proves the coefficient assertion. At $r=j$ the nonzero coefficient has magnitude at least $A(1)$ by Section 1, giving the claimed exclusion.
