# Weighing the moment equations from both ends

**Rudik Rompich · Round sixteen · proof draft for review**

This addresses the [terminal run obstruction](../round15/dense.md#8-a-limitation-of-the-two-estimates). A signed count difference may be too small to determine a shift by [local comparison](local.md). We bound how many positions can be this small in terms of the size of the original difference. The key is to estimate the same intermediate polynomial from the past in its higher moments and from the future in its lower moments.

## 1. The signed system

Use $D$ consecutive blocks of $b=\lfloor q/5\rfloor$ shifts, $d=Db$, $K=q+d$, $q$ sufficiently large and $D\le q/64$. Let $M=M_1$, $\log M\ge K^{20}$ and $M_j/M_{j-1}\ge M_j^{16/q}$ for $2\le j\le D$. Use the simultaneous intervals of [round fifteen](../round15/dense.md#2-additional-matrix-choices), including the local matrices needed in [the position proof](../round15/positions.md) and [the signed comparison](local.md). Write $T_i$ for the scale of shift $s_{i+1}$ and $S_i$ for the sum of the first $i$ shifts.

Use $a=(z-1)/z^2$, $\partial=-z\,d/dz$ and $[F]_v=(\partial^v F)(1)$. At a genuine collision [the position theorem](../round15/positions.md) gives a signed system
$$
 F_0=P-z^hP',\qquad B_i=F_i(1),\qquad
 aF_{i+1}=z^{s_{i+1}}F_i-B_i,\qquad
 [F_d]_v=0\quad(0\le v\le q).
$$
Here the histories have common shifts after the first and $h=s'_1-s_1$. The proof below applies directly to any signed system with integer $B_i$. Suppose
$$
 |[F_0]_v|\le X R^v\quad(0\le v\le K),\qquad 1\le R\le M .
$$
For a block of scale $W$ ending at time $t$ let
$$
 A_t=\max_{0\le v\le K-t}|[F_t]_v|W^{-v}.
$$
Call $i$ in this block strong if
$$
 B_i\ne0,\qquad |B_i|W^{-i}\ \ge\ W^{-8} A_t W^{-t}. \tag{1}
$$
The exponents here use global indices. Since $t-i$ is unchanged by local indexing, this is precisely the comparison with the output of the same block. Other indices are called weak.

**Claim.** If $i_0$ is the first nonzero index and $p$ is the number of strong indices, then
$$
 (K-p-i_0)\log M\ \le\ \log X+K\log R+O(K^6). \tag{2}
$$
In particular the estimate allows terminal runs of zeros and many separated clusters of zeros. No density assumption is made about any suffix.

## 2. Scales assigned to rows

Set $m=K-p$. Assign the strong indices in increasing order to rows $m+1,\ldots,K$ in increasing order. Let $\lambda_v$ be the corresponding scale on each assigned row, and $M$ on rows $1,\ldots,m$. Put
$$
 C_0=1,\quad C_v=\prod_{r=1}^v\lambda_r,\qquad
 g(W)=\max_{0\le v\le K}W^v/C_v.
$$
The sequence $\lambda_v$ is nondecreasing. Thus $g(W)=W^J/C_J$ for $J=\#\{1\le v\le K:\lambda_v\le W\}$. It is also attained at any row assigned to a column of scale $W$. Set
$$
 U_0=XR^K M^{-m},\qquad
 U_i^*=|B_i|T_i^{-i}g(T_i),\qquad U=\max(U_0,\max_i U_i^*).
$$

In the identity
$$
 F_0\equiv\sum_{i<d} B_i a^i z^{-S_{i+1}}\pmod{(z-1)^{K+1}} \tag{3}
$$
write $A_{vi}=[a^i z^{-S_{i+1}}]_v$. Then $|A_{vi}|\le e^{O(K\log K)}T_i^{v-i}$ by finite differences, with zero for $v<i$. For rows $v\ge m$, $|[F_0]_v|/C_v\le U_0$.

For the $p$ strong columns on the assigned rows use the matrix
$$
 \left(\frac{A_{vi} T_i^i}{C_v g(T_i)}\right)_{v,i}.
$$
All entries are at most $e^{O(K\log K)}$ in magnitude. By [the single-column minor bound](../round15/dense.md#2-additional-matrix-choices), its determinant has magnitude at least $e^{-O(K^5)}$. Indeed the scale factor $\prod_i T_i^{v(i)-i}$ there cancels exactly, since $g(T_i)=T_i^{v(i)}/C_{v(i)}$ at each assigned row $v(i)$. The cofactor bound gives
$$
 \max_{\rm strong} U_i^*
 \le e^{O(K^5)}\left(U_0+\max_{\rm weak} U_i^*\right). \tag{4}
$$
Use zero for an empty maximum. This step uses an arbitrary subset of single columns and requires no paired row condition.

## 3. A bound at every cut

For a block ending at time $t$ with scale $W$ and maximizing row $J$ as above, put $E=a^t z^{-S_t}F_t$. There are two formulas through degree $K$,
$$
 E=F_0-\sum_{i<t}B_i a^i z^{-S_{i+1}},
 \qquad
 E\equiv\sum_{i\ge t}B_i a^i z^{-S_{i+1}} .
$$
We show
$$
 |[E]_v|W^{-v}g(W)\le e^{O(K\log K)}U
 \quad (0\le v\le K). \tag{5}
$$

For $v\ge J$ use the first expression. Each earlier scale $T_i\le W$ satisfies
$$
 (T_i/W)^v g(W)\le (T_i/W)^J g(W)=T_i^J/C_J\le g(T_i).
$$
For $F_0$ itself the bound is $X(R/W)^v g(W)\le XR^J/C_J\le U_0$ because $J\ge m$. For $v\le J$ use the second expression. Now each scale $T_i\ge W$ satisfies exactly the same displayed inequality, with both ordering comparisons reversed. This proves (5).

Undoing the factor $a^t z^{-S_t}$ gives
$$
 A_t W^{-t}g(W)\le e^{O(K^2)}U. \tag{6}
$$
For details set $z=e^{-x/W}$. In this coordinate the Taylor coefficients of $E$ through degree $K$ are bounded by (5) divided by $g(W)$. Multiply by
$$
 (-W)^t x^{-t}\exp(-(S_t+2t)x/W)
 \left(\frac{x/W}{1-e^{-x/W}}\right)^t.
$$
This multiplier is exactly $z^{S_t}a^{-t}$. The analytic part after removing $(-W)^t x^{-t}$ is at most $e^{O(K)}$ on the unit circle, using $S_t\le2tW$ and $W$ large. The pole consumes $t$ orders. Cauchy's estimate and restoration of factorials give (6) through order $K-t$.

Consequently each weak column has $U_i^*\le M^{-8}e^{O(K^2)}U$. Substitution in (4) and $\log M\ge K^{20}$ give $U\le e^{O(K^6)}U_0$. In particular if $i_0\le m$, integrality and $g(T_{i_0})\ge(T_{i_0}/M)^m$ give
$$
 M^{-i_0}\le U_{i_0}^*\le e^{O(K^6)}XR^KM^{-m}.
$$
This proves (2). The case $i_0>m$ is automatic.

## 4. Where the first nonzero index lies

If the input representatives are distinct at normalized order $k<K$, or are the same representative with $h\ne0$, then $[F_0]_v\ne0$ at some $v\le k$. In (3) every summand starts at its own order $i$. Thus $i_0$ exists and $i_0\le k$. In the remaining case $P=P'$ and $h=0$ the paths are identical by position recovery. In particular padding to $K\ge4k$ allows a large fraction of strong positions even when the first difference is late. This is the purpose of the extra shifts.

## 5. Approximate agreement and large input differences

For the iteration we need the estimate **before** the two outputs agree exactly. Assume instead
$$
 |[F_d]_v|\le Z M_D^v\quad(0\le v\le q).
$$
Use the [robust local comparison](robust.md) with the following enlarged norm in (1), with $r=d-t$,
$$
 A_t^*=A_t+W^{16} Z M_D^{-r}(M_D/W)^{K-t}.
$$
Write $p$ for the number of strong positions with this norm. Then for every $0\le k\le K$,
$$
 u:=\max_{v\le k}|[F_0]_v|
 \ \le\ e^{O(K^6)}M^k
 \left(X R^K M^{-(K-p)}
       + Z M_D^{q+16}/M^K\right). \tag{7}
$$
No integrality is needed in (7).

Indeed (3) has the additional term $E_d=a^d z^{-S_d} F_d$. Its row $v$ is zero for $v<d$ and bounded by $e^{O(K\log K)}Z M_D^{v-d}$ otherwise. This follows by the same Taylor substitution as in Section 3, this time multiplying by the analytic factor $a^d z^{-S_d}$ at scale $M_D$. Its contribution after dividing by $C_v$ is at most $e^{O(K\log K)}Z M_D^q/M^K$ since $C_v\ge M^v$. Likewise in the future expression in (5) its contribution after scaling is at most
$$
 e^{O(K\log K)}Z M_D^{-d}g(M_D)
 \le e^{O(K\log K)}Z M_D^q/M^K
$$
by the future-scale inequality there. Include $U_Z=Z M_D^{q+16}/M^K$ in the definition of $U$ and on the right of (4) inside the parentheses. The extra term of $A_t^*$ times $W^{-t}g(W)$ is at most $U_Z$, since $g(W)\le (W/M)^K$. Hence the same absorption gives $U\le e^{O(K^6)}(U_0+U_Z)$.

Finally use the full signed expansion for rows $v\le k$ at scale $M$. For $k\le m$ we have $C_v=M^v$ and $g(T_i)\ge(T_i/M)^v$ by choosing row $v$, so $|[F_0]_v|M^{-v}\le e^{O(K\log K)}U$, as desired. For $k>m$ the initial bound $u\le XR^k\le M^k U_0$ proves (7) directly.

With $w=\log M$, if
$$
 e^{O(K^6)}M^k Z M_D^{q+16}/M^K\le u/2,\qquad u>0
$$
where the implied constant is the one in (7), it follows that
$$
 p w\ \ge\ (K-k) w-\log(XR^K/u)-O(K^6). \tag{8}
$$
This is stronger for large input differences. It is the reason for retaining a reciprocal distance sum in [the iteration](separation.md).

## 6. An explicit constraint on a final run of equality

If $s$ consecutive zeros occur at the end of $B_0,\ldots,B_{d-1}$, then $p\le d-s$. In the exact case these missing positions alone imply by (7)
$$
 (q+s-k)w\le \log(XR^K/u)+O(K^6).
$$
For a fixed genuine input pair and first offset, every earlier position forced by the signed test saves at least a factor $M$ in the upper bound for the number of paths, independently of this run. In particular with the scales of [separation.md](separation.md), a pair with $u\ge e^{L-\lambda K w}$ has at most
$$
 d-p\le \lambda K+O(K/(\log k)^4)
$$
weak positions for $0\le\lambda\le1$, including every zero. This follows from (8) and the size estimates there, and applies to exact collisions and the specified near collisions. It does not require the terminal run to be short in advance.
