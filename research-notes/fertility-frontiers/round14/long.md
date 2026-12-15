# Bounded multiplicity after a fixed number of operations

Use [restricted histories](../round10/testable.md), with either initial mode. Two polynomials are in the same normalized class of order $k$ if they agree through degree $k$ at $z=1$ after multiplying one by an integral power of $z$. This is the [projection convention](../round11/projection.md) since $u=1-1/z$ has a simple zero at one. In particular order two means equality of the triple $(H,D\bmod H,N)$.

**Theorem.** Fix a prefix, possibly empty. For any $d\ge1$ put
$$
 k_d=9d^2-4d-1,\qquad M_d=(4^d-1)/3 .
$$
Among continuations of exactly $d$ operations and with a prescribed string of modes, at most $M_d$ lead to any specified normalized class of order $k\ge k_d$. The bounds are uniform in the prefix, the endpoint and the shifts. No coprimality assumption is needed.

**Counting consequence.** Given any fixed $d$, count all distinct pairs of histories through count $Y$ in the same normalized class of order $k_d$ for which the shorter remainder after removing a longest common prefix has length at most $d$. The other remainder can have **any** length. Their number is at most $Y^{\alpha+o(1)}$, where $\alpha$ is the [growth exponent of all restricted histories](pressure.md#1-statement). In particular this covers four against arbitrary length at order 127. For the first three lengths the [earlier bound](../round13/shallow.md) of $Y^{9/7+o(1)}$ already applies at order two. Here the order grows with the allowed shorter length.

Indeed above a prefix of count $r$, put $X=Y/r$. For every fixed $\sigma>\alpha$ there are $O_\sigma(X^\sigma)$ possible opposing histories by [the uniform counting bound](pressure.md#1-statement). For each, apply the theorem to each of at most $2^j$ mode strings at length $1\le j\le d$. The resulting bound is $O_\sigma(8^d X^\sigma)$. A strict extension cannot preserve the count, so no zero-length remainder is needed. Sum over all prefixes using $\sum r^{-\sigma}<\infty$ from [the same proof](pressure.md#4-removing-the-cutoff), then take fixed exponents arbitrarily close to $\alpha$. The [earlier summable weight](../round13/shallow.md#1-a-summable-weight-on-all-histories) independently gives $O_d(Y^{9/7})$. Alternatively, each opposing history has $O(\log Y)$ prefixes, so one can multiply the unweighted count of all histories by $O(8^d\log Y)$. This last bound even gives $Y^{\alpha+o(1)}$ for $d=o(\log Y)$ at order $k_d$.

The [fixed-order projection](../round11/projection.md#1-one-fewer-coefficient) permits a fixed order higher than two when seeking a power lower bound. To apply this result in that approach one still needs a bound on the remaining pairs, with both remainders longer than $d$. This theorem gives no uniform projection from an order growing with $Y$.

## 1. A sparse identity for three continuations

Use the formal empty input $P=1$. Otherwise $P$ is the polynomial of the fixed prefix. Set $r=P(1)$, $K=z-1+z^{-1}$, $a=(z-1)/z^2$. Write the common mode string as $e_1,\ldots,e_d$, and let $l_h=\sum_{v\le h} e_v$, $l=l_d$. In history $i$ the shifts are $s_{ih}$, with $S_{ih}=\sum_{v\le h}s_{iv}$. The initial shift on the empty input is the initial exponent. Put $P_{i0}=P$, $H_{ih}=P_{ih}(1)$ and use the lift
$$
 aP_{ih}=z^{s_{ih}}K^{e_h}P_{i,h-1}-H_{i,h-1}.
$$
By hypothesis there are integers $t_i$ such that all $z^{-t_i}P_{id}$ agree modulo $(z-1)^{k+1}$. Let $V$ denote one of them and put
$$
 q_i=S_{id}-t_i,\qquad A_i=z^{q_i}K^l,\qquad
 B_i=\sum_{h=1}^d H_{i,h-1} a^{h-1} z^{q_i-S_{ih}}K^{l-l_h}.
$$
Iteration gives
$$
 A_i P-B_i=a^d z^{-t_i}P_{id}
 \equiv a^d V\pmod{(z-1)^{k+d+1}}. \tag{1}
$$

Each $B_i$ has at most $m=(3d^2-d)/2$ nonzero Laurent coefficients. Indeed the $h$th term has exponent range containing at most $h+2(d-h)=2d-h$ positions. A Laurent polynomial with at most $b$ terms vanishing to order $b$ at one is identically zero. Apply $(z\,d/dz)^j$ at one for $0\le j<b$ and use the Vandermonde determinant on the distinct exponents.

If $q_i=q_j$, (1) implies $B_i=B_j$, since $k+d+1\ge6m$. Thus the two aligned outputs agree identically. Every nonempty legal output starts at degree two with a positive coefficient, hence $t_i=t_j$. For clarity, reversal of a lift recovers its input before applying the lift as $[z^2]P_{ih}+aP_{ih}$, since the padded polynomial has positive lowest exponent. Given the mode and the lowest degree of the preceding polynomial (zero for the empty input and two otherwise), its lowest exponent determines the shift. Divide by the corresponding $z^sK^e$ and repeat. Thus the two histories are identical. We may take all $q_i$ distinct.

For any three histories the determinant of the three rows
$$
 (1,z^{q_i},B_i)
$$
vanishes to order at least $k+d+1$ by (1). It has at most $6m$ terms. Therefore it vanishes **identically**, regardless of how far apart the shifts lie.

If there are at least two histories, fix two of them, 1 and 2. There are rational functions
$$
 P_*=(B_1-B_2)/(A_1-A_2),\qquad U_*=A_1P_*-B_1
$$
satisfying the exact simultaneous identities
$$
 A_iP_*-B_i=U_* \quad\text{for every }i . \tag{2}
$$
This follows by the determinant identity for each further row, since the second column can be multiplied by $K^l$. The denominator defining $P_*$ has a simple zero at one, because $q_1\ne q_2$. Thus (1) gives $P_*-P=O((z-1)^{k+d})$ and $U_*-a^dV=O((z-1)^{k+d})$ at one. Both rational functions are nonzero by $P(1)>0$, $V(1)>0$ and $k\ge1$.

## 2. Reading the first shift at infinity

For a nonzero rational function let its degree be the degree of its numerator minus that of its denominator, and its leading coefficient the ratio of the leading coefficients. These are the power and coefficient of its leading term at infinity. Denote the degrees of $P_*,U_*$ by $p,u$.

We now assume $d\ge2$. Divide (2) by $A_i$ to get
$$
 P_*=U_*/A_i+\sum_{h=1}^d H_{i,h-1}a^{h-1}z^{-S_{ih}}K^{-l_h}. \tag{3}
$$
The summands have strictly decreasing degrees $1-h-S_{ih}-l_h$ since every shift and mode is nonnegative. The first term in the sum has degree $-s_{i1}-e_1$ and leading coefficient $r$. The degree of $U_*/A_i$ is $u-q_i-l$.

* If these two degrees tie and the leading terms cancel, then $u-q_i-l>p$ and $q_i-s_{i1}=u-l+e_1$.
* Except at the at most one index with $u-q_i-l=p$, all other possibilities force $-s_{i1}-e_1=p$, fixing the first shift.

In the cancellation case use the fact that $z^{s_{i1}}K^{e_1}/A_i$ is constant across that case. Multiplying (3) by $z^{s_{i1}}K^{e_1}$ yields a **fixed** rational function
$$
 C=r+z^{s_{i1}}K^{e_1}U_*/A_i
   =z^{s_{i1}}K^{e_1}P_*-
   \sum_{h=2}^d H_{i,h-1} a^{h-1}z^{s_{i1}-S_{ih}}K^{e_1-l_h}. \tag{4}
$$
On the right the first function has degree $s_{i1}+e_1+p$ and leading coefficient $\operatorname{lc}(P_*)$. The subtracted sum has degree $-1-s_{i2}-e_2$ and leading coefficient
$$
 H_{i1}=P'(1)+r s_{i1},
$$
which strictly increases with the first shift because $K'(1)=0$ and $r>0$.

If the first function gives the degree of $C$, that degree fixes the first shift. If the subtracted sum has strictly higher degree, $H_{i1}=-\operatorname{lc}(C)$ fixes the shift. The only remaining possibility is cancellation of the two leading terms, which requires $H_{i1}=\operatorname{lc}(P_*)$. This last case also covers $C=0$. Thus (4) contributes at most three first shifts.

In total, apart from at most one individual history, all histories have at most **four** possible first shifts. For $d=1$ the final count already determines the shift for a fixed mode. For $d\ge2$, fix each of the at most four first shifts. This fixes the new prefix, and induction applies to its remaining $d-1$ operations since $k_d\ge k_{d-1}$. We get $1+4M_{d-1}=M_d$, proving the theorem.

## 3. Exact checks

Run `python3 -B long.py` to reproduce [long.txt](long.txt). The script compares direct monomial lifts with the Laurent expansion (1), tests its support bound, checks reversal and the determinant identity with small legal histories, and verifies the numerical order and multiplicity bounds. The nontrivial cancellations at infinity are tested by separate exact rational examples. These checks illustrate the algebra. They do not assert that distinct legal histories actually give a collision of the indicated high order.
