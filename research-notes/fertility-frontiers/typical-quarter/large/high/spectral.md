# Averaging the Fourier coefficients before using their spacing

**Rudik Rompich · proof draft**

Use [the Fourier notation](../projections/sieve.md) for the [thinned pools](../thin.md), with
$$
 H=X^{a},\qquad a=0.161,\quad \alpha=0.00372,\quad \rho=0.03775.
$$
Each of five disjoint prime intervals contains $\asymp H^{1+\alpha}$ labels in total. At a prime $h\asymp H$ the label set $D_h$ consists of $L_h\ll H^\rho$ distinct nonzero residues modulo $h$. Only these pool hypotheses are used here.

**Proposed improvement.** In the normalized mean square on $(X,2X]$, with $M$ the mean parameter, the following terms together cost $O(M^2 X^{-0.00008})$.

* All terms with one, two or three active primes.
* Four active primes and reduced numerator $|t|\le X^{0.5138}$, previously $X^{0.30}$.
* Five active primes and $|t|\le X^{0.1979}$, previously $X^{0.16}$.

The last two estimates allow arbitrary subsets, or replacement of $t$ by $mt\bmod q$ for **any one** fixed integer $m$ coprime to the active denominators $q$ considered. The bounds are uniform in $m$, which can depend on $X$. For that $m$ each estimate simultaneously covers **all** arcs $|mt-\ell q|\le T$ around $\ell/m$, including arcs with large $|t|$. The interval of allowed remainders can also be translated. Section 5 gives a separate bound for many multipliers at once for five active primes, under $m|k|\le X^{0.1748}$ where $k$ is the signed remainder.

We use the [dual large sieve of Montgomery and Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1) twice, first in the numerator variable to control coefficient energy, then in the integer variable. We make no uniformity assumption about label locations inside $\mathbb Z/h\mathbb Z$.

## 1. Reduction to a product average

Fix the active positions $J$, $j=|J|\in\{4,5\}$, $Q=H^j$, $S=H^{1+\alpha}$. Write $q$ for the product of one prime per active position, $r$ for the passive prime if $j=4$ and $r=1$ if $j=5$. Use
$$
 S_i=\sum_{h\text{ in pool }i}L_h\asymp S,\qquad
 U_h(t)=\sum_{d\in D_h} e(td/h),\qquad e(x)=\exp(2\pi i x).
$$
Write $M_P=\sum_r L_r/r$, $w_r=L_r/(rM_P)$, with $L_1=M_P=w_1=1$ in the empty case. Thus $M\asymp M_P S^j/Q$. For four active positions,
$$
 \sum_r w_r=1,\qquad \max_r w_r\ll H^{-1+\rho-\alpha}.
$$

The Fourier coefficient is
$$
 c(q,t)=\frac{M_P}{q}\sum_r w_r \prod_{h\mid q,\ h\ {\rm prime}} U_h(-tr).
$$
Let $I$ be any interval of $T$ consecutive integers. We may retain just some reduced fractions $t/q$ with $mt\equiv k\pmod q$ for some $k\in I$. Restrict to $q$ coprime to $m$. For fixed $q$, each $k$ gives at most one such reduced fraction modulo one. Replace $D_h$ by $-m^{-1}D_h\bmod h$ at every retained prime. Denote the transformed sums again by $U_h$. After replacing the sum over retained fractions by the sum of nonnegative squares over all $q$ and $k\in I$, we get
$$
 \frac1{M^2}\sum_{q,t\ {\rm retained}}|c(q,t)|^2
 \ll \frac{T}{S^j}\,\mathcal A_j,
 \qquad
 \mathcal A_j=\mathbb E_{k\in I}
 \sum_{r,s} w_r w_s \prod_{i\in J} B_i(k;r,s), \tag{1}
$$
where
$$
 B_i(k;r,s)=\frac1{S_i}\sum_{h\text{ in pool }i} U_h(rk)\overline{U_h(sk)}.
$$
Indeed bound $q^{-2}\ll Q^{-2}$ **before** expanding the squares, then factor the independent sums over active primes. We may include all primes dividing $m$ by assigning them any sets of their original sizes in the enlarged nonnegative sum. These added terms are used only for the majorant. The normalization $S_i$ always uses the full pool.

## 2. Arithmetic of the local differences

For fixed $r,s$, let $Z_i(r,s)$ be the contribution to $B_i$ of $rd=sd'\bmod h$ and put $E_i=B_i-Z_i$. Then $0\le Z_i\le1$, $Z_i(r,r)=1$ and $|E_i|\ll H^\rho$. Each nonzero numerator $rd-sd'\bmod h$ has multiplicity at most $L_h$, since $s$ is a unit. All the nonzero frequencies are reduced fractions with prime denominator. The squared coefficient sum of $E_i$ is therefore at most
$$
 S_i^{-2}\sum_h L_h^3\ll H^{-1-\alpha+2\rho}=D.
$$
For distinct positions $i,l$, the product $E_i E_l$ has squared coefficient sum $\ll D^2$. Each sum of two frequencies has reduced denominator the product of its different primes. This identifies the primes by their disjoint pools, then the two nonzero numerators by reduction modulo each prime. There are no coincident frequencies across these choices. The circular spacings are $\gg H^{-2}$ for one position and $\gg H^{-4}$ for two. Thus uniformly in $r,s$,
$$
 \mathbb E_k |E_i|^2\ll(1+H^2/T)D,\qquad
 \mathbb E_k |E_i E_l|^2\ll(1+H^4/T)D^2. \tag{2}
$$

For $r=s$ and $j=4$ or $5$, expanding $\prod_i (1+E_i)$ and bounding any two error factors by Cauchy–Schwarz in (2), all others trivially, gives
$$
 \mathbb E_k \prod_i B_i(k;r,r)\ll 1
 \quad\text{if}\quad T\ge H^{1+j\rho-\alpha}. \tag{3}
$$
Indeed all terms with at least two errors are bounded by a constant times $(1+H^2/T)H^{-1-\alpha+j\rho}$. For one error use its second moment. This proves $\mathcal A_5\ll1$ throughout the indicated range. For $j=4$ the diagonal contributes $O(H^{-1+\rho-\alpha})$ to $\mathcal A_4$.

## 3. The off-diagonal passive primes

Take $j=4$ and $r\ne s$. We first prove
$$
 \sum_{r\ne s} w_r w_s Z_i(r,s)\ll H^{-1+2\rho-\alpha},\qquad
 \sum_{r\ne s} w_r w_s Z_i(r,s) Z_l(r,s)\ll H^{-2+4\rho-2\alpha} \quad (i\ne l). \tag{4}
$$
For fixed $h,d,d',r$, one congruence fixes $s\bmod h$, hence $O(1)$ choices. The cost is $O(\max w_s)$ times $\sum L_h^2/S_i\ll H^\rho$. For the second bound fix two primes from different pools and two corresponding pairs of labels. Their congruences fix $s/r$ modulo a product $\asymp H^2$. There are $O(1)$ distinct feasible pairs of different passive primes. To see this, fix one solution $(r_0,s_0)$. The determinant $sr_0-s_0 r$ is a multiple of that product of absolute size $O(H^2)$, so takes $O(1)$ values. Each value gives one residue class for $r\bmod r_0$ since $s_0$ and $r_0$ are coprime. This gives $O(1)$ possibilities for $r$ and determines $s$. Two factors $\max w_r$ and the two label-pair sums now give (4).

For $T\ge H^2$ expand $\prod_i(Z_i+E_i)$ and bound as follows.

* At least two $Z$ factors cost $O(H^{-2+6\rho-2\alpha})$ by the second bound of (4) and the trivial bound on the other factors.
* One $Z$ factor costs $O(H^{-1+2\rho-\alpha} D H^\rho)$ by the first bound of (4) and Cauchy–Schwarz on two of the three errors using (2).
* Four errors cost $O((1+H^4/T)D^2)$ by Cauchy–Schwarz between two disjoint pairs in (2).

Including the diagonal, and using $5\rho<1$, gives
$$
 \mathcal A_4\ll H^{-1+\rho-\alpha}+\frac{H^{2+4\rho-2\alpha}}{T}. \tag{5}
$$

## 4. Back to the original interval

Distinct reduced fractions have spacing $\gg Q^{-2}$. For the retained terms $G$ of a given $J$, (1) and the dual large sieve now give
$$
 \frac{\|G\|_X^2}{M^2}\ll (1+Q^2/X)\frac{T}{S^j}\mathcal A_j.
$$
Here $\|G\|_X^2=X^{-1}\sum_{X<n\le 2X}|G(n)|^2$. Take $T\asymp X^\theta$, with harmless upward rounding by a fixed factor to cover both signs. Shorter intervals can be enlarged. For five active primes we need $\theta>a(1+5\rho-\alpha)=0.19078983$ to apply (3), and the final exponent is
$$
 \theta+5a(1-\alpha)-1 = \theta-0.1979946.
$$
For four active primes use $\theta>2a$, so the exponents of the two terms in (5) after multiplication are respectively
$$
 \theta+ a(3+\rho-5\alpha)-1=\theta-0.51391685,
 \qquad a(6+4\rho-6\alpha)-1=-0.01328252.
$$
This gives the stated bounds together with [the previous estimate for at most three primes](../projections/sieve.md#2-all-denominators-with-at-most-three-primes). The [rational and finite checks](spectral.py) test these margins and both Fourier identities underlying the argument.

The remaining large numerators are still essential. For example, using this argument at $T\asymp Q$ for five positions reintroduces the full spacing loss $X^{0.61}$. The result needs cancellation only within the coefficient energy up to the stated cutoffs. Extending the bounds to all numerators would require further information, for instance cancellation across nearby but distinct fractions.

## 5. All small rational multipliers simultaneously for five active primes

For this part take $j=5$. We can discard every reduced $t/q$ for which some $m\ge1$ and nonzero $k$ satisfy
$$
 (m,q)=1,\qquad mt\equiv k\pmod q,\qquad m|k|\le X^{0.1748}. \tag{6}
$$
In fact **any** subset of this union has squared norm $O(M^2 X^{-0.00008})$. Its proof uses two counting arguments on rational numbers. This extends the earlier single interval result in the multiplier direction, while the larger cutoff $0.1979$ for a single multiplier is still useful.

Coprimality in (6) is automatic. A common prime $h$ of $m,q$ also divides $k$, forcing $m|k|\ge h^2\gg X^{0.322}$. Divide $k,m$ by their common divisor, a unit modulo $q$. Split the remaining primitive pairs into $O(\log^2 X)$ boxes $m\le B$, $0<|k|\le K$, $BK\le 4X^{0.1748}$ by rounding up to powers of two. We may enlarge each box to satisfy $BK\ge H$. Denote its set of reduced fractions $x=k/m$ by $\mathcal X$. At each active position put
$$
 A_i(x)=S_i^{-1}\sum_{h\nmid m\ \text{in pool } i}
 |U_h(k\bar m)|^2,\qquad m\bar m\equiv1\pmod h.
$$
Here $\bar m$ is chosen separately at each prime $h$. Always $0\le A_i\ll H^\rho$. For each $q,x$ there is at most one corresponding $t\bmod q$. By nonnegativity, summing the coefficient squares for a union of boxes costs at most their sum over boxes, allowing repeated coverage. As in (1), a single box costs
$$
 \frac1{M^2}\sum_{q,t\ \text{in box}}|c(q,t)|^2
 \ll S^{-5}\sum_{x\in\mathcal X}\prod_{i=1}^5 A_i(x). \tag{7}
$$

**First moment in a box.** Fix $h$ and a residue $y$. The primitive pairs with $k\bar m\equiv y\pmod h$ give vectors $(m/B,k/K)$ in a rectangle of area two. Order by increasing slope. Consecutive vectors have determinant at least $h/(BK)$ since the original integer determinant is a nonzero multiple of $h$. Each triangle spanned by the origin and two consecutive vectors has area at least $h/(2BK)$. These triangles lie in the rectangle and have disjoint interiors. Thus the number of vectors is at most $1+4BK/h$. By Parseval, $\sum_y |U_h(y)|^2=hL_h$, so
$$
 \sum_{x\in\mathcal X} A_i(x)\ll BK+H\ll BK. \tag{8}
$$

**Exceptional set, by counting coincident reductions.** For any $N$-element subset $\mathcal Y\subset\mathcal X$, let $n_h(y)$ count its fractions reducing to $y$ modulo $h$, excluding denominators divisible by $h$. Then
$$
 \sum_{h\ \text{in pool }i}\sum_y n_h(y)^2 \ll HN+N^2.
$$
Indeed the diagonal has at most $O(H)$ primes per fraction. Each pair of different fractions has a nonzero cross determinant of size at most $2BK$, divisible by at most $O(1)$ primes of size $\asymp H$. Also $\sum_y |U_h(y)|^4\le h L_h^3$ by Parseval and the maximum bound. Cauchy–Schwarz in $(h,y)$ gives
$$
 \sum_{x\in\mathcal Y} A_i(x)
 \ll S_i^{-1}\big(HN+N^2\big)^{1/2}\big(H^{1+2\rho} S_i\big)^{1/2}
 \ll (HN+N^2)^{1/2}H^{\rho-\alpha/2}.
$$
In particular, at most $O(H)$ fractions in the box can have $A_i(x)>C H^{\rho-\alpha/2}$ for a sufficiently large fixed $C$. Otherwise the last estimate fails on that very subset.

On the union of the five exceptional sets use the maximum bound for all five factors. Elsewhere bound four factors by the improved threshold and sum the fifth using (8). This proves
$$
 \sum_{x\in\mathcal X}\prod_{i=1}^5 A_i(x)
 \ll H^{1+5\rho}+BK\,H^{4\rho-2\alpha}.
$$
Applying the large sieve once to the union, using (7), gives a normalized squared norm of order at most
$$
 (\log X)^2 X^{-0.1979946}
 \left(H^{1+5\rho}+X^{0.1748}H^{4\rho-2\alpha}\right).
$$
The savings before logarithms are $0.00660585$ and $0.00008144$. The latter uses the strict inequality $0.1748<0.17488144$. This proves the claim. These bounds can be combined with Section 4 by taking a disjoint partition of the retained frequencies and using the triangle inequality.
