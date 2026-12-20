# Shared prime factors in the six-position Fourier test

**Rudik Rompich · working argument prepared with OpenAI Codex**

The earlier [six-position experiment](../frontiers/six.md) has prefix scale $X^{0.846}$. Even arbitrary label supply at that scale now encounters the [eleven-thirteenths obstruction](inventory.md). Here we move just past that threshold, eliminate the lift sums at shared primes including passive multipliers, and discard short ranges of determinants. The signed cancellation problem remains open.

## 1. A changed range

Retain the notation of the six-position note. Put $H=X^a$ with
$$
 a=0.1414,\qquad \alpha=0.0014,\qquad \rho=0.012.
$$
Use six disjoint prime pools with $S_i\asymp H^{1+\alpha}$ distinct labels in each and $L_h\le H^\rho$ distinct nonzero labels at a prime $h$. This is a hypothesis. Under the [new projected supply](typical.md), set $256L=\log_2(3^i H)$ for the interval $(3^iH,2\cdot3^iH]$. Thin the input to reciprocal mass $2^{0.35846L}+O(1)$ and use the original placement with this larger prime scale. The projected count is at most $2^{2.6616L}$. Since $256\alpha<0.35846$ and $2.6616+0.35846<256\rho$, placement gives enough labels and the total record count already enforces the per-prime cap. This uses the original unmarked records, without the switches of [the cube construction](cube.md).

Thus $b\asymp X^{0.8484}$, $M=\sum 1/b\asymp X^{0.00118776}$ and the final shift has size $X^{0.1516}$ up to constants, since $7a<1$. As in the previous note, the bounds for four active positions, five with two or more shared primes, and six with at least three shared primes use
$$
 a(6+2\rho-6\alpha)<1,\quad a(7+\rho-6\alpha)<1,\quad
 a(6+6\rho-6\alpha)<1.
$$
The admissible low numerator cutoffs for $j=5,6$ are now $X^{0.293},X^{0.152}$ since the exponents are strictly between $a(1+j\rho-\alpha)$ and $1-aj(1-\alpha)$. For the next argument **retain all numerators**. Each removed low band has norm $o(M/\sqrt{\log X})$ by the previous spacing bound. Thus the full and band-truncated norms meet that little-oh target simultaneously, by the triangle inequality. The original full shared-denominator estimates hold without band truncation. This avoids imposing a numerator cutoff inside a complete sum.

## 2. Summing the lifts

Fix the same active set in both terms, size $j=5$ or 6. For primitive denominators $q=gA,\ q'=gB$ let $g$ be the product of their $\ell$ common primes. Then $g,A,B$ are pairwise coprime. Expand the two averages over passive products $r,s$, keeping their probability weights. When $j=6$, $r=s=1$. At $h$ let $D_h$ be its labels and $U_h(v)=\sum_{d\in D_h}e(vd/h)$ where $e(x)=\exp(2\pi i x)$.

At difference $k/(gAB)$ modulo one with $0<|k|<gAB/X$ the primitive numerators solve
$$
 tB-t'A\equiv k\pmod{gAB}.
$$
Require $(k,AB)=1$ or there are no solutions. Off the common factors we have $t=k\bar B\bmod A$ and $t'=-k\bar A\bmod B$. At each $h\mid g$ independently use $x=t\bmod h$, $y=t'\bmod h$ with $Bx-Ay=k$ and $xy\ne0$. The sum over these local choices of $U_h(-rx)\overline{U_h(-sy)}$ equals
$$
 W_h=h\!\!\sum_{\substack{d,d'\in D_h\\Ard=Bsd'\bmod h}}
       e(-kr\bar B d/h)
   -L_h U_h(-kr\bar B)-L_h U_h(-ks\bar A)
   +\mathbf1_{h\mid k}L_h^2 .
$$
Indeed substitute $x=\bar B(k+Ay)$ on the full line and sum over $y$. Remove the two axes and restore their intersection. This extends the [single-prime identity](../large/high/shared.md) to different passive factors. CRT multiplies the local answers. Thus at fixed $k,r,s$ the contribution before the real part and triangular kernel is
$$
 \frac{M_P^2}{g^2 AB}
 \prod_{l\mid A,\ l\ {\rm prime}} U_l(-rk\bar B)
 \prod_{l\mid B,\ l\ {\rm prime}} U_l(-sk\bar A)
 \prod_{h\mid g,\ h\ {\rm prime}} W_h ,
$$
where $M_P$ is the passive reciprocal mass. The negative sign in the second product comes from conjugation. The triangular weight and center phase depend only on $k/(gAB)$, so the sum may be performed before either is inserted.

## 3. A short determinant estimate

Fix $\ell\in\{1,2\}$ with $2\ell\le j$. For **each** nonzero $k$ the sum of absolute values of the last display over admissible denominators, normalized by $M^2$, is
$$
 \ll H^{-\ell+j(\rho-\alpha)} .
$$
This estimate takes absolute values only after all lifts at common primes have been summed. It is uniform in $r,s$.

To see this, choose the shared positions in boundedly many ways. At a shared prime bound $|W_h|$ by the compatible-pair term plus $3L_h^2$. Expand the product and let $C$ be the subset of shared primes where compatibility is required. Choose the shared primes and two labels at each at total cost at most $(O(H^{1+\alpha+\rho}))^\ell$ by $\sum L_h^2\le H^\rho S_i$. Choose $A$ with its labels at cost $O(H^{(j-\ell)(1+\alpha)})$. The compatibility conditions force $B$ into one residue class modulo $\prod_{h\in C}h$. Since $B\ll H^{j-\ell}$ and $|C|\le j-\ell$, at most $O(H^{j-\ell-|C|})$ integers qualify. Factorization identifies their positions uniquely. Use the cap $H^{(j-\ell)\rho}$ for the remaining labels. The factors $h$ in the compatible terms cost $O(H^{|C|})$, exactly cancelling the class saving. Finally $M_P^2/(g^2 AB M^2)\ll H^{-2j(1+\alpha)}$. Combining proves the estimate. Passive averaging does not change it.

Consequently the following full-lift contributions may be removed with a power saving.

| Active positions | Shared primes | Discard all $0<|k|\le$ |
|---:|---:|---:|
| 5 | 1 | $X^{0.133}$ |
| 6 | 1 | $X^{0.132}$ |
| 6 | 2 | $X^{0.273}$ |

The [exact check](frequencies.py) verifies the strict margins and 5,936 local phase identities by integer coefficient vectors modulo the prime cyclotomic polynomial. The remaining open test is the [signed sum](../frontiers/six.md#bands-and-the-remaining-question) with the new sizes, all numerators, the discarded determinant ranges removed and **all disjoint pairs still present**. A bound $o(M^2/\log X)$ on its positive part would suffice. Even success leaves the total mass ceiling $O(X^{0.00118776})$ for this sparse family.
