# One coefficient detects the full parameter count away from the low-degree edge

Research draft for Rudik Rompich, developed with OpenAI Codex. This proposed proof uses the [window construction](middle-windows.md) and the [prefix bound](middle-prefixes.md). It requires independent review.

Fix composite $h>1$ and $0<\varepsilon<1$. Let $S_h(K,i)$ be the maximum number of distinct values of the **single coefficient**
$$
 [z^{L-1-i}]C_2(V;z),\qquad L=3K,
$$
within a family of 3-uniform words on $K$ letters having identical complete endpoint records and $(T,M,H)=(1,0,h)$.

**Proposition.** For all sufficiently large $K$, uniformly for $0\le i\le(1-\varepsilon)(L-1)$,
$$
 S_h(K,i)=\Theta_{h,\varepsilon}\bigl((i+1)^{\kappa(h)}\bigr).
$$
The upper bound permits varying endpoint polynomials and varying middle counts. The statement leaves out the regime of degree $o(K)$ in the original polynomial.

The prefix bound proves the upper estimate. For $\kappa=0$ the passive construction suffices. Otherwise take the maximizing construction of the window theorem, with a constant spacing adjustment specified below. We show that two different parameter tuples are distinguished by the coefficient itself.

## 1. Reading a single coefficient

Put $M_0=L-1$, $u=1+z$, $r=1/u$ and $\rho=1-\varepsilon$. Use the normalized polynomials $R$ of the window construction. For a series $F(r)$ define
$$
 \mathcal A(F)=\sum_{j=0}^i [r^j]F\, b_j,\qquad b_j=\binom{M_0-j}{i-j}
$$
and set $b_j=0$ for $j>i$. On the final normalized polynomial this recovers the desired coefficient, by expanding $u^{M_0}R(1/u)$. For $0\le j\le i$ and $d\ge0$,
$$
 b_{j+d}/b_j\le \rho^d.
$$
For every fixed rational series $F$ with denominator a power of $1-r$ and $F>0$ throughout $[0,\rho]$,
$$
 c\,b_j\le\mathcal A(r^j F)\le C\, b_j                         \tag{1}
$$
for all large $K$, uniformly in $j$ and $i$ in this range. Indeed the ratio on the middle term divided by $b_j$ differs by $o(1)$ from $F((i-j)/(M_0-j))$. For fixed $d$, the product of the $d$ successive binomial ratios differs uniformly from $((i-j)/(M_0-j))^d$ by $o(1)$ as $M_0-j\ge\varepsilon M_0$. If $i-j<d$ both quantities tend uniformly to zero for $d>0$. The remaining tail is uniformly small since the Taylor coefficients grow polynomially and the weights are bounded by $\rho^d$. Compactness gives (1), with common constants for any fixed finite set of these series.

## 2. Isolating the first differing variable

Let $m=\kappa(h)>0$ and choose the variable bands of §4 of the window construction, using $D=\lfloor i/(100\cdot4^m)\rfloor$. Within each band restrict to positive odd lengths in one congruence class modulo an even constant $J$ to be chosen. For large $i$ there are still $\gg_{h,\varepsilon}(i+1)^m$ tuples. All correction exponents are at least $D$ and at most $i$. Successive bands are separated even after adding earlier lengths. More precisely a correction for variable $j$ lies between $4^{j-1}D$ and $2(4^j-1)D/3+O_h(1)$, leaving at least $D$ before any correction for variable $j+1$ once $i$ is large.

Compare two tuples at their first differing variable. Let the smaller correction exponent be $\ell$ and the larger $\ell+\Delta$ with $\Delta\ge J$. Subtract the series with the smaller exponent from the other. The difference is
$$
 F(r)\left\{r^\ell(A+B r)-r^{\ell+\Delta}(A+B' r)\right\}+E(r),          \tag{2}
$$
where $F$ belongs to a fixed finite set as in (1), $A\ge1$, $B\ge0$, $0\le B'\le(1+\Delta)B$, and
$$
 \operatorname{ord} E\ge\ell+D,\qquad
 |[r^j]E|\ll_h (i+1)^{O_h(1)}\quad(0\le j\le i).
$$

To verify (2), use the explicit formulas of the window construction.

* A raw gap or a final tight $Y=U_b$ in a full step contributes the negative correction with denominator $1-r$ and positive numerator $\beta M(Y)$, where $M(Y)=1$ for the varying tight word. In the two-gap initial core the varying padding of $Y$ leaves $M(Y)$ unchanged. The same form applies there. Absorb the denominator into $F$ and take $B=B'=0$.
* A varying padding immediately before $Q$ gives a pure negative monomial with positive coefficient unchanged under that padding. Again $B=B'=0$.
* Padding the core $B_0$ before a full step gives the correction of equation (2) of the window construction. The common multiplier includes $R_Y$. Here $A=\beta=M(B_0)$, $B=\beta+\gamma$ with $\gamma$ the linear coefficient after the shorter padding, and $B'=B+\Delta\beta$. This follows from multiplication by $u^\Delta$ between the two padded choices. In particular $B\ge A$.

For clarity about the error term, delete every correction for a later variable in both expressions. Those terms start at least $D$ degrees past $\ell$ even if their scalar coefficients depend on previous choices. The remaining operations above the differing variable are multiplication by fixed units and by other factors from the same construction. The other factors coincide through the relevant degree. Inside the multiplier of the differing correction, deleting every earlier correction changes it only at degree at least $D$. All common terms independent of the differing variable cancel. The fixed factors left in $F$ are products of the passive normalized polynomials, the fixed $F_B$ of the window construction, $1/(1-r)$, $(1-r+r^2)/(1-r)$ and constant one. Each is positive on $[0,\rho]$ by its formula or positive original cut polynomial for $z>0$. At zero each equals one. The fixed initial core when $c=1$ has the same property. Single joins with tight words and padding at positive order act as identities. Thus there are only finitely many fixed multipliers.

All scalar coefficients in this expansion are polynomially bounded in $i+1$. One direct verification starts from the fixed blocks and tight words, whose coefficients of any fixed low degree are polynomially bounded in their lengths. Before completion every variable length is $O_h(i+1)$ and there are boundedly many joins, separated steps and modifications. Each formula through any fixed degree uses only boundedly many additional low degrees of its inputs, because division is by at most a fixed power of $z$. The same holds for every scalar $\beta,\gamma,M(Y)$ above. After completion the variable number of padding operations is invisible in the normalized formula, and the remaining multipliers are fixed units. Expanding the bounded number of products to index $i$ gives the claimed polynomial bound on $E$.

## 3. Domination after coefficient extraction

By (1) the first term of (2) contributes at least
$$
 c(A b_\ell+B b_{\ell+1}).
$$
The second term has absolute contribution at most
$$
 C(1+\Delta)\rho^\Delta (A b_\ell+B b_{\ell+1}).
$$
Choose $J$ large enough that $C(1+\Delta)\rho^\Delta<c/3$ for every $\Delta\ge J$. Finally the error has absolute contribution at most
$$
 O_h((i+1)^{O_h(1)})\rho^D b_\ell,
$$
which is at most $c b_\ell/3$ for all sufficiently large $i$ since $D$ grows linearly in $i$ for fixed $h$. Thus the difference is strictly positive. The finitely many smaller indices require only one completed word after reducing the lower constant. This proves the proposition. $\square$

The same separated box works throughout a bulk interval $i_0\le i\le(1-\varepsilon)(L-1)$ with large $i_0$. Choose its bands using $i_0$ and keep $J$ fixed. For the error estimate expand the bounded number of terms in (2) as shifted fixed rational series with scalar coefficients polynomial in $i_0+1$. Bound their tails using $\sum_{d\ge0}(d+1)^C\rho^d<\infty$, independently of $i$. This gives the same error bound with $D$ and the polynomial factor set by $i_0$. Hence the order of tuples by coefficient agrees at each such index, with a common box of size $\gg(i_0+1)^m$. No such pairwise claim is made down to reversed index zero, where all leading coefficients equal one.

The [transcript](coefficient_attack.txt) of the [pairwise checks](coefficient_attack.py) records 105,552 comparisons on seven finite boxes. The last example gives a collision at ordinary degree one. See the [boundary analysis](middle-edge-six.md).
