# Approximate terminal moments and exact positions

**Rudik Rompich · Proof draft for review**

The [exact position comparison](../round15/positions.md) and the [local signed test](local.md) tolerate small errors at the terminal moments. We give the dependence on the scales, since a bound that loses a power of the last scale per shift would be too expensive here.

## 1. Notation and parameters

Let $q$ be sufficiently large, $b=\lfloor q/5\rfloor$, $1\le D\le q/64$, $d=Db$ and $K=q+d$. Use $D$ blocks of $b$ ordinary shifts and the simultaneous intervals of [the local test](local.md#1-setting-and-conclusion). Set
$$
 w=\log M\ge K^{20},\qquad M_j=M^{(1+32/q)^{j-1}},\quad 1\le j\le D,\qquad
 \Gamma=KD/q+q .
$$
We have $M_1=M$, $M_j/M_{j-1}\ge M_j^{16/q}$ for $j\ge2$, and
$$
 \log M_D\le 2w,\qquad \log(M_D/M)\le64(D/q)w. \tag{1}
$$
Indeed $(1+32/q)^D\le e^{32D/q}$ with $32D/q\le1/2$. The same argument below works for any scales satisfying these inequalities and gaps.

Write $\partial=-z\,d/dz$, $[V]_m=(\partial^m V)(1)$ and $a=(z-1)/z^2$. A step on a signed Laurent polynomial is
$$
 aF_{i+1}=z^{s_{i+1}}F_i-B_i,\quad B_i=F_i(1).
$$
Suppose the final moments satisfy
$$
 |[F_d]_m|\le Z M_D^m \qquad(0\le m\le q) \tag{2}
$$
for a specified $Z\ge0$.

## 2. Error after reversing a tail

At a block end $t=jb$ let $G=F_t$, $W=M_j$, $r=d-t$, and set
$$
 A_t=\max_{0\le m\le K-t}|[G]_m|\, W^{-m},
 \qquad E_t= Z M_D^{-r}(M_D/W)^{K-t}. \tag{3}
$$
For $r>0$,
$$
 |[G]_m|W^{-m}\le
 \exp(O(K^7))\left(A_t(W/M_{j+1})^{q+1-m}+ E_t\right)
 \qquad(0\le m\le q). \tag{4}
$$
For $r=0$ use just $E_t=Z$. If instead $|[G]_v|\le H R^v$ through $K-t$ for some $1\le R\le M_{j+1}$, the part involving $A_t$ in the bound on $|[G]_m|$ can be replaced by
$$
 H \exp(O(K^7)) R^m (R/M_{j+1})^{q+1-m} . \tag{5}
$$
The error in the same unscaled bound is still $W^m E_t\exp(O(K^7))$.

To prove this let $S$ be the sum of the tail shifts. Reversing gives the single-column expansion of [matrix.md, Section 3](../round15/matrix.md#3-the-earlier-moments) with additional term
$$
 V=a^r z^{-S} F_d.
$$
Its moments below $r$ vanish. For $r\le v\le q+r$, the order-$r$ finite difference of a degree-$v$ monomial has degree at most $v-r$ in the original exponent. More explicitly a monomial $z^l$ of $F_d$ contributes
$$
 \sum_{u=0}^r(-1)^{r-u}\binom ru(S-l+2r-u)^v .
$$
After division by $M_D^{v-r}$ this is a polynomial in $l/M_D$ of degree at most $v-r$, with coefficients at most $\exp(O(K\log K))$ in magnitude. This follows by the finite-difference integral formula or binomial expansion using $S/M_D\le2K$. Therefore
$$
 |[V]_v|\le Z\exp(O(K\log K))M_D^{v-r}
 \le E_t\exp(O(K\log K)) W^v.
$$
Apply the row-replacement estimate [(3) of the multiscale proof](../round15/matrix.md#2-the-matrix-with-several-scales) separately to the high rows of $G$ and of $V$. Indeed the high rows on the right of the single-column system are those of $G-V$, and its low rows are obtained by a linear map from its high rows. For the second contribution use $R=W$ there and drop the gain $(W/M_{j+1})^{q+1-m}\le1$. Adding the low rows of $V$ proves (4) and (5).

## 3. Approximate agreement forces exact positions

Start two ordinary histories with nonzero polynomials of nonnegative integral coefficients and degree at most $1\le R_0\le M^{1-16/q}$. Denote the two polynomials after $i$ steps by $P_i,P'_i$ and their counts by $H_i,H'_i$. Suppose that some integer $h$ satisfies
$$
 |[P_d-z^hP'_d]_m|
 \le (H_d+H'_d) M_D^m \exp(-100\Gamma w)\qquad (0\le m\le q). \tag{6}
$$
Then $h=0$, $s_i=s'_i$ for $2\le i\le d$, and $|s_1-s'_1|\le R_0\exp(O(K^5))$.

**Proof.** Use the backwards induction of [positions.md](../round15/positions.md#2-information-supplied-by-a-known-tail). It suffices to establish its estimate (2) for the end of each block. The last block has (6), which suffices directly. At an earlier block end $t=jb$, assume the terminal alignment has already been shown to be zero and all shifts in the later tail agree except possibly its first one. Write $h_t=s'_{t+1}-s_{t+1}$. By induction $|h_t|\le R_j\exp(O(K^5))$ where $R_j=4K M_j$. Thus the tail is a signed evolution from
$$
 G=P_t-z^{h_t}P'_t,\qquad
 |[G]_v|\le(H_t+H'_t)\exp(O(K^6))R_j^v
 \quad(0\le v\le K-t).
$$
Its terminal difference is exactly $P_d-P'_d$. Since $R_j\le M_{j+1}$, (5) after division by $W^m$, $W=M_j$, gives the original contribution at most $(H_t+H'_t)\exp(O(K^8))W^{-7}$ for $m\le q/2$. For the new contribution use $H_d+H'_d\le(H_t+H'_t)(6K M_D)^r$ by the ordinary degree and mean bounds. From (1), (3) and (6),
$$
 E_t\le(H_t+H'_t)\exp\big(O(K\log K)-100\Gamma w+64(KD/q)w\big).
$$
This error, even multiplied by $\exp(O(K^7))$, is smaller than $(H_t+H'_t)W^{-7}$. Hence the [local comparison under approximate agreement](../round15/positions.md#3-a-local-comparison-under-approximate-agreement) applies unchanged. It sets the current alignment to zero, identifies all shifts of the block after its first, and bounds the first difference as required for the next block. The proof always uses (6) at the original terminal time.

## 4. A signed comparison with arbitrary tolerance

For any $Z\ge0$ fix a signed polynomial at the start of block $j$. Call a continuation admissible here if it satisfies (2). Use $A_t,E_t$ from (3), $W=M_j$ and
$$
 A_t^*=A_t+W^{16}E_t.
$$
Mark a global position $i$ in this block when
$$
 B_i\ne0,\qquad |B_i|W^{-i}\ge W^{-8} A_t^* W^{-t}. \tag{7}
$$
The conclusion of [the local test](local.md#1-setting-and-conclusion) holds simultaneously for these marks over all admissible continuations. In fact it also holds with right side in (7) divided by two.

Indeed (4) gives, for $m\le b-1$,
$$
 |[G]_m|W^{-m}
 \le \exp(O(K^7))(A_t W^{-64/5}+E_t)
 \le A_t^* W^{-12}.
$$
The last block has this immediately from (2). Minimize $A_t^*$ over the completions and repeat [the paired comparison](local.md#3-resolving-the-positions). For a global index $i=t-b+v$ with local index $v$ and local cumulative sum $S_{v+1}$ it gives
$$
 \frac{|B_i|}{W^v}\frac{|S_{v+1}-\widetilde S_{v+1}|}{W}
 \le \exp(O(K^3)) A_t^* W^{-b-12}.
$$
Thus at a mark the integer difference is zero, even allowing the factor two. If $A_t^*=0$, the assertion holds at every nonzero $B_i$. The minimum can depend on the fixed prefix but is independent of the mark set, so the successive counting argument applies.

In particular a sufficient alternative marking rule is $B_i\ne0$ and
$$
 A_t W^{-t}\ge e^{200\Gamma w} Z M_D^{-d},
 \qquad |B_i|W^{-i}\ge W^{-8} A_t W^{-t}.
$$
Indeed $W^{16} E_t W^{-t}=W^{16}Z M_D^{-d}(M_D/W)^K\le e^{200\Gamma w} Z M_D^{-d}$ by (1), so $A_t^*\le2A_t$ on such a block.

## 5. Finite checks

Run [local.py](local.py) with Python 3.9 or newer to reproduce [the output](local.txt). The tests construct signed Laurent examples backwards with all 64 zero patterns on six positions, first with zero terminal polynomial and then with a nonzero terminal perturbation. They check 4,992 tail moments, 1,536 local moments, the low-moment bound with the corrected norm, 27 paired matrices and 160 changes of a shift with compensating changes in the next shift. These changes preserve every active cumulative sum and the input in the exact examples. The examples test the algebra and are not asserted to come from words. They do not verify the asymptotic constants.
