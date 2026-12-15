# Keeping the recovered positions while working back through the shifts

Use the ordinary lifts and notation of [the block theorem](blocks.md). Here $q$ is the final order, $b=\lfloor q/5\rfloor$, $D\ge1$ is the number of blocks, $d=Db$ and $k=q+d$. We take $q$ sufficiently large, $D\le q/64$ and $\log M\ge k^{20}$. The shifts in block $j$ have scale
$$
 M_1=M,\qquad M_j/M_{j-1}\ge M^{16/q}\quad(2\le j\le D).
$$
The [local recovery](positions.md) additionally assumes gaps of at least $M_j^{16/q}$, which imply this condition. All estimates below are uniform. We need two facts. Once some positions are known exactly, one can control the earlier moments through order $q$ with **no loss of order per block**. Once all positions are known, integer recovery for the counts uses only the smallest scale and the original support bound.

## 1. A simultaneous choice of intervals

Choose one interval per position, of radius $\exp(-k^7)M_j$ in block $j$, centered at an increment in $(5/4,7/4)$ times $M_j$. Write $y_v$ for the successive partial sums of reference increments **within** a block, starting the index $v$ at zero. We can make the following choices simultaneously.

* For each block, every square derivative matrix on consecutive monomials of degrees $J,\ldots,J+2b-1$ through degree $k$, with derivative orders $v,v+1$ at $y_v$, is invertible for $J\ge1$. Also include the first matrix of [Section 2](blocks.md#2-choosing-the-intervals) with the extra pair at zero.
* For every tail starting at a block boundary (including the whole list), number its letters from $i=0$ to $l-1$. For every $0\le r<l$ take the indices $r,\ldots,l-1$. In each nonempty intersection with a block take the square submatrix with columns $i$ there, evaluating derivatives of orders $i$ at the respective $y_v$, and **rows of degrees $q+1+i$** for the same index range.

The determinants are nonzero polynomials by assigning the highest rows to the last variable first, exactly as in the block proof. The order of differentiation attached to each column is always within its assigned degree. We may include the [extra determinants for arbitrary suffixes](dense.md#2-additional-matrix-choices), whose nonvanishing is established there by the same leading term argument. The number of matrices is at most $\exp(O(k))$ and each determinant has degree $O(k^2)$. Thus interpolation on the product on a rational grid of common denominator $\exp(O(k))$ per increment suffices to avoid all zeros. Every selected determinant has magnitude at least $\exp(-O(k^3))$ by clearing denominators. Every entry and every needed derivative of a monomial on $[-1,4k]$ has size $\exp(O(k\log k))$. The inverse norms are at most $\exp(O(k^3))$. These choices depend on no input history.

## 2. The matrix with several scales

Fix such a tail of $l$ lifts, writing $s_1,\ldots,s_l$ for the shifts in it, $S_i=\sum_{j=1}^i s_j$, and $T_i$ for the scale assigned to $s_{i+1}$. Define
$$
 A_{ji}=\sum_{v=0}^i(-1)^{i-v}\binom iv(S_{i+1}+2i-v)^j
 \qquad (0\le i<l,\ 0\le j\le q+l).
$$
Use columns $i=r,\ldots,l-1$ and rows $j=q+1+r,\ldots,q+l$ to form a square matrix $A^{(r)}$. Put $m=q+1+r$. We claim
$$
 |\det A^{(r)}|\ge e^{-O(k^4)}\prod_{i=r}^{l-1}T_i^{q+1}. \tag{1}
$$

Indeed $A_{ji}=0$ for $j<i$. Otherwise dividing by $T_i^{j-i}$ gives $(-1)^i$ times an average of the $i$th derivative of $t^j$ near $S_{i+1}/T_i$ by repeated finite differences. This scaled entry is bounded by $\exp(O(k\log k))$. The relative coordinate differs from $y_v$ in the corresponding block position by at most $k e^{-k^7}+2k M^{-16/q}$, since the tail starts at a block boundary. The averaging radius is at most $2k/M$. Thus the scaled entry differs from the signed reference derivative by at most $\exp(-k^7/2)$ for large $k$.

In a determinant term assigning row $j_i$ to column $i$, the scale factor is $\prod T_i^{j_i-i}$. It is maximized by assigning the rows in increasing order, by interchanging inversions. Terms assigning a different **set** of rows to some scale have at least one inversion between different scales, losing a factor at least $M^{16/q}$. The terms with maximal scale, divided by $\prod T_i^{q+1}$, sum to the product of the within-block determinants of scaled entries. Their reference product has magnitude at least $\exp(-O(k^4))$ by Section 1. The perturbation costs at most $k!\exp(O(k^2\log k))\exp(-k^7/2)$ in absolute value and the remaining terms cost at most $k!\exp(O(k^2\log k))M^{-16/q}$. Both are negligible. This proves (1).

Two consequences will be used for a system $A^{(r)}v=w$ where
$$
 |w_j|\le H e^{O(k^6)}R^j,\qquad 1\le R\le T_r .
$$

1. The first coordinate satisfies
$$
 |v_r|\le H e^{O(k^7)} R^m/T_r^{q+1}. \tag{2}
$$
Indeed in the determinant replacing the first column by $w$, a term is bounded, up to the common factor $H e^{O(k^6)}$ and the other scaled entry bounds, by $R^{j_r}\prod_{i>r}T_i^{j_i-i}$. Its maximum assigns the smallest row to $R$ and the rest in increasing order. Divide by (1).
2. For $0\le j<m$ one has
$$
 \left|\sum_{i=r}^{l-1} A_{ji}v_i\right|
 \le H e^{O(k^7)} R^j(R/T_r)^{m-j}. \tag{3}
$$
Write the row as a linear combination of the square matrix rows. The coefficient of row $a$ is the determinant ratio replacing row $a$ by row $j$. Each term in that numerator has lost a factor at least $T_r^{a-j}$ relative to the maximum scale, since replacing $j$ back by $a$ in that term gains $T_i^{a-j}\ge T_r^{a-j}$ at the column where it occurs. This comparison concerns only scale factors, including when a coefficient vanishes. Using (1) and the entry bounds, sum $H e^{O(k^7)} R^a/T_r^{a-j}$ over $a\ge m$. This proves (3).

## 3. The earlier moments

Suppose two histories agree **exactly** through order $q$ at the end of this tail, and all its shifts except possibly the first are identical. Write $P,P'$ for the tail inputs, of degrees at most $R\le T_0$, with counts $H_0,H'_0$. Suppose
$$
 h=s'_1-s_1,\qquad |h|\le e^{O(k^5)}R .
$$
For $0\le j\le q$ we have
$$
 \left|(z\partial_z)^j(P-z^hP')(1)\right|
 \le (H_0+H'_0)e^{O(k^8)}R^j(R/T_0)^{q+1-j}. \tag{4}
$$

To see this multiply the output relation by $a^l$, where $a=(z-1)/z^2$, and divide by $z^{S_l}$. Every removed term has the same position in the two expansions because the suffix sums $S_l-S_{i+1}$ agree. Through order $q+l$ we obtain
$$
 P-z^h P'\equiv\sum_{i=0}^{l-1}(H_i-H'_i)a^i z^{-S_{i+1}} .
$$
Apply $(-z\partial_z)^j$ at one. On the right this gives precisely the entries $A_{ji}$ times the respective count differences. On the left the absolute value is bounded by $(H_0+H'_0)(R+|h|)^j$, within the hypotheses for (3). Take $r=0$. The important point is that each use of (4) starts from the same exact terminal agreement, regardless of how many blocks have already been compared.

## 4. Exact mass recovery at the end

Suppose now the whole list has exact terminal agreement and matching shifts from the second onward, with $|s'_1-s_1|\le e^{O(k^5)}R$, original degrees at most $R\le M$ and counts at most $x$. If
$$
 M^{q+1} > e^{k^9}x R^k , \tag{5}
$$
all removed counts are identical. Indeed in order $r=0,\ldots,d-1$ delete the columns already known to have zero difference. Equation (2) bounds the absolute difference at column $r$ by
$$
 2x e^{O(k^7)} R^{q+1+r}/T_r^{q+1}<1.
$$
Here $q+1+r\le k$, so integrality proves equality. Consequently the input polynomials agree up to the shift $h$ through order $k$. Taking one representative per normalized class fixes the input and forces $h=0$ by its linear coefficient. This proves injectivity once the [position argument](positions.md) has supplied the hypotheses.
