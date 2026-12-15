# Localizing the signed differences at every block

**Rudik Rompich · proof draft for review**

In [the earlier dense-suffix argument](../round15/dense.md), a fixed input pair forces some common shifts in a suffix where there are enough moment equations. Here the shifts in **each** block can be tested conditionally on the preceding shifts. The test uses the signed moment size at the end of the current block.

## 1. Setting and conclusion

Write $\partial=z\,d/dz$ and $a=(z-1)/z^2$. Use $D$ blocks of $b=\lfloor q/5\rfloor$ ordinary lifts, final order $q$, $d=Db$, $k=q+d$, with $q$ sufficiently large. In block $j$ the scale is $W=M_j$. Use the [simultaneous matrix choice](../round15/matrix.md#1-a-simultaneous-choice-of-intervals) with $\log M_1\ge k^{20}$ and $M_{j+1}/M_j\ge M_{j+1}^{16/q}$. Include in the choice one further paired matrix per block, as specified below. As in that proof take interval radii $e^{-k^7}M_j$. The argument uses just the asserted matrix estimates, which depend on $k$ through these margins.

Fix the signed Laurent polynomial $F$ entering block $j$. Write $F_0=F$ and within the block set
$$
 B_i=F_i(1),\qquad aF_{i+1}=z^{s_{i+1}}F_i-B_i,\qquad
 S_i=\sum_{v=1}^i s_v,\qquad G=F_b .
$$
A successful continuation consists of this block's shifts and all subsequent shifts for which the terminal signed polynomial vanishes at one through order $q$. In particular this includes the common shifts arising from a collision after the [position comparison](../round15/positions.md). The first input in that application is $P-z^hP'$ with fixed difference $h$ between the first shifts. We make no positivity assumption on $F$.

Let $r=(D-j)b$ be the number of shifts still to come after this block. Define
$$
 A=\max_{0\le m\le q+r}\frac{|\partial^mG(1)|}{W^m}.
$$
In a successful continuation mark each local index $0\le i<b$ with
$$
 B_i\ne0,\qquad |B_i|/W^i\ \ge\ A W^{-b-8}. \tag{1}
$$

**Local claim.** Given $F$ and the shift intervals, there exist constants $u_0,\ldots,u_{b-1}$ such that in **every** successful continuation
$$
 S_{i+1}=u_i \quad\text{at every marked index }i.
$$
The constants can be taken from a single successful continuation, with no need to fix the mark set or bin the norm $A$. In the last block every nonzero $B_i$ is marked. If there is no successful continuation the assertion is vacuous.

## 2. Tail precision relative to the signed norm

Suppose $r>0$. In the tail following the block, use letters $t_1,\ldots,t_r$ and partial sums $T_i=\sum_{v=1}^i t_v$. Write $C_i$ for the signed constant at the input of its step $i+1$. Unrolling the tail gives
$$
 G\equiv \sum_{i=0}^{r-1} C_i a^i z^{-T_{i+1}}
 \pmod{(z-1)^{q+r+1}}.
$$
Indeed multiply the terminal agreement by $a^r$ and remove its total shift. Applying $(-\partial)^m$ at one gives exactly the single columns of [the multiscale matrix](../round15/matrix.md#2-the-matrix-with-several-scales). On rows $q+1,\ldots,q+r$ the absolute values are bounded by $A W^m$ by definition. Apply (3) there with first column zero in zero-based indexing, right-side parameters $H=A$, $R=W$, and smallest tail scale $M_{j+1}$. For $0\le m\le q$ this gives
$$
 \frac{|\partial^mG(1)|}{W^m}
 \le A\exp(O(k^7))\left(\frac{W}{M_{j+1}}\right)^{q+1-m}. \tag{2}
$$
The row replacement proof uses only the bounds on the signed moments, so it remains valid even for severe cancellations. For $A=0$ the conclusion holds directly. For $r=0$, success forces $A=0$ and all these moments vanish exactly.

For $m\le b-1$ the right side is at most $A\exp(O(k^7))W^{-64/5}$, since $q+1-m\ge 4q/5$ and $M_{j+1}/W\ge W^{16/q}$. In particular it is at most $A W^{-12}$ for large $k$. These estimates use the same exact terminal vanishing at every block, independent of any earlier approximation.

## 3. Resolving the positions

For a Laurent polynomial $V$ and a test polynomial $f$ put
$$
 \mathcal M_f(V)=\sum_l [z^l]V\, f(-l/W).
$$
Use rows $f(t)=t^m$ for $0\le m\le2b-1$. Expand the block exactly,
$$
 F=\sum_{i=0}^{b-1} B_i a^i z^{-S_{i+1}}+a^b z^{-S_b}G .
$$
On each of the chosen rows the last term contributes at most
$$
 \exp(O(k\log k))\, A W^{-b-12}. \tag{3}
$$
Indeed for a monomial of exponent $l$ in $G$ the test is
$$
 \sum_{v=0}^b(-1)^{b-v}\binom bv
 f\big((S_b-l+2b-v)/W\big).
$$
As a polynomial in $l/W$ it vanishes for $m<b$ and otherwise has degree at most $m-b\le b-1$. Its coefficients are bounded by $W^{-b}\exp(O(k\log k))$, since it is a finite difference of order $b$ and mesh $1/W$ at an offset of magnitude at most $3k$. Equivalently expand each monomial and cancel powers of $v$ below $b$. The moment estimate from Section 2 proves (3).

Choose a successful continuation minimizing $A$ among the finitely many possibilities, denoting its data by tildes. Compare any other successful continuation to this one. Their left sides agree because $F$ was fixed. For
$$
 L_i(t)f=W^i\sum_{v=0}^i(-1)^{i-v}\binom iv
 f(t+(2i-v)/W),\qquad t_i=S_{i+1}/W,
$$
the two columns at $i$ are $L_i(t_i)$ and its divided difference between $t_i,\widetilde t_i$ (the derivative for equal points). The corresponding unknown multipliers are
$$
 (B_i-\widetilde B_i)/W^i,\qquad
 (\widetilde B_i/W^i)(t_i-\widetilde t_i).
$$
For the bound with $B_i$ in place of $\widetilde B_i$ simply interchange the two column arguments and reverse the subtraction. In both systems (3) bounds each right side by $2\exp(O(k\log k)) A W^{-b-12}$ because $\widetilde A\le A$.

The extra matrix requested in Section 1 has the reference derivatives of orders $i,i+1$ at the successive partial sums $y_i$ of the reference increments in this block. Its rows start at degree **zero**, through $2b-1$. Its determinant is a nonzero polynomial. Maximizing exponents of the last point first assigns rows $2i,2i+1$ to point $i$ with nonzero leading coefficient up to sign $(2i)_i(2i+1)_i$, using falling factorials. In particular the pair at $i=0$ is legal. Including these determinants does not change the grid or inverse-norm bounds in [the simultaneous choice](../round15/matrix.md#1-a-simultaneous-choice-of-intervals). By the [finite-difference perturbation estimate](../round15/blocks.md#3-location-of-the-two-input-supports), the actual matrices have inverse norm at most $\exp(O(k^3))$ uniformly, with column signs $(-1)^i$ absorbed. Both arguments of each divided difference are within $ke^{-k^7}$ of the same reference point.

Consequently
$$
 \frac{|B_i|}{W^i}\,\frac{|S_{i+1}-\widetilde S_{i+1}|}W
 \le \exp(O(k^3)) A W^{-b-12}.
$$
For $A>0$ at a mark, this bounds the integer difference by $\exp(O(k^3))W^{-3}<1$. If $A=0$ the right side vanishes, so the same equality holds whenever $B_i\ne0$. Thus $u_i=\widetilde S_{i+1}$ works simultaneously for all marked positions.

## 4. Conditional counting

Given the preceding blocks and the marked set of this block, the unmarked shifts determine every marked shift in chronological order. At a marked index subtract the already known partial sum from $u_i$. Even though a minimizing continuation can depend on the whole entering polynomial, the existence of these constants bounds each fiber over the prefix uniformly. Hence for a prescribed pattern of $m_j$ marks in block $j$, the total number of successful paths is at most
$$
 \prod_{j=1}^D (2 M_j)^{b-m_j}
$$
by successive counting. A union over all mark sets introduces at most $2^d$. No independence of the signed norms from the shifts is claimed or required.
