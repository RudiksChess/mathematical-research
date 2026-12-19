# A six-factor Fourier test above the new obstruction

**Research draft for Rudik Rompich.** This is a reduction for the [large-prefix question](tree.md), with an explicit open inequality. It adapts the [five-factor spectral estimates](../large/high/spectral.md) and [pair method](../large/high/pairs.md). None of the estimates below establish a new lower bound for the typical coefficient.

## Parameters and supply

Write $H=X^a$ with $a=0.141$. In each of six disjoint intervals $(3^iH,2\cdot3^iH]$ of primes take $S_i\asymp H^{1+\alpha}$ distinct prime-residue labels, with $L_h\le H^\rho$ labels per prime $h$, where $\alpha=0.0015,\rho=0.014$. This is an assumption for the Fourier test. The [larger alphabet](letters.md) provides a candidate source. Use its final records in each interval with $216L=\log_2(3^i H)$, thinning by reciprocal mass to $2^{0.32606L}+O(1)$ before placement. Each record hits each prime at most once. There are at most $2^{(2.694+0.32606)L+O(1)}$ records, and the prime and collision estimates give at least a constant times $H\,2^{0.32606L}/\log H$ distinct labels. The inequalities in [six.py](six.py) absorb constant and logarithmic losses. No extra marker is required.

For each tuple take $b=\prod h_i$ and $D=\sum(b/h_i)d_i$ for labels $d_i\bmod h_i$. Let $F(n)$ count tuples hitting $n\equiv D\bmod b$, and put $M=\sum_{\rm tuples}1/b$. Then
$$
 b\asymp X^{0.846},\quad M\asymp X^{0.001269}.
$$
For donor words of count $h$ the derivative divided by count is $O(h)$ by the spare length and cut bounds. Thus at a prime hit in $(X,2X]$ the required tight shift is $\asymp X^{0.154}$, since $H=o(X^{0.154})$. The [donor switches](../large/high/words.md) use 18 padding units and supply seven consecutive slopes before deleting zero. Different hitting tuples at the same prime give different $b<p$ by factorization and the local congruences. The four-slope inequality would therefore give at least $F(p)^{4/7}-1$ nonzero offsets. The displayed prefix counts apply to these particular witnesses. Other witnesses could realize the same offsets more cheaply.

## Passive primes and shared denominators

Use the [Fourier expansion](../large/projections/sieve.md) with six positions. For an active subset $J$ of size $j>0$, write $q$ for the product of its primes, $r$ for the passive product, $L_r=\prod_{h\mid r}L_h$, $M_P=\sum_r L_r/r$ and $w_r=L_r/(rM_P)$. Empty products are one. At primitive frequency $t/q$ the coefficient is
$$
 c_J(q,t)=\frac{M_P}{q}\sum_r w_r\prod_{h\mid q} U_h(-rt),\qquad
 U_h(v)=\sum_{d\text{ at }h}\exp(2\pi i vd/h).
$$
Normalize all energies by $M^2$. Use the probability weights in [the signed-pair note, §1](../large/high/pairs.md#1-a-positive-weight-localizes-the-differences-exactly). Their Fourier transform has support within $1/X$ of zero and their mass on each integer of the interval is $\gg1/X$. Spacing $\delta$ costs $O(1+1/(X\delta))$ times coefficient energy.

* For $j\le3$, Parseval and Jensen give coefficient energy $O(H^{-j\alpha})$, and $H^{2j}<X$.
* For $j=4,5$, put $k=6-j$. Full Parseval over $t\bmod q$ counts label pairs satisfying $rd_h=sd'_h\bmod h$ for every active prime, with passive weights $w_rw_s$. Extending the sum of squares to all $t$ is legitimate before expanding. After summing over active primes the resulting bound is $O(H^{-j\alpha})$ times the weighted number of these pairs divided by $\prod_{i\in J} S_i$, since $q\asymp H^j$. The diagonal $r=s$ in this last normalized count costs at most $\max w_r\ll H^{-k(1+\alpha-\rho)}$. For $r\ne s$ fixing active labels fixes the ratio $s/r$ modulo $q$. There are boundedly many reduced ratios because $q\gg H^{2k}$ and all components are $O(H^k)$, by cross multiplication or spacing of ordinary fractions on a bounded interval. More explicitly, compared with one reference reduced pair, the determinant is one of $O(1)$ multiples of $q$, and different fractions in the same modular class are separated by $\gg q/H^{2k}$. A reduced ratio has $O(H^{k-1})$ representations since the shared passive product omits at least one prime. Charging $(\max w_r)^2$ and using $\sum L_h^2/S_i\le H^\rho$ per active position gives $O(H^{k-1-2k(1+\alpha-\rho)+j\rho})$ for the off-diagonal. At $j=4$ this is $H^{-3+8\rho-4\alpha}$, smaller than the diagonal. At $j=5$ it is $H^{-2+7\rho-2\alpha}$, also smaller.
* Thus all $j=4$ are negligible by spacing, since $a(6+2\rho-6\alpha)<1$. For $j=5$, pairs sharing at least two active primes are negligible even after restricting frequencies. Group by each common two-prime divisor and use spacing $\gg H^2/H^{10}$ within a group. The absolute kernel bound costs $O(1+H^8/X)$ and each denominator is in ten groups. Here $a(7+\rho-6\alpha)<1$.

For $j=6$, first keep the entire primitive sum at each $q$. For denominators sharing $\ell\ge3$ primes expand the two products of six centered indicators as in [the five-factor proof, §3](../large/high/pairs.md#3-at-least-two-shared-primes-for-five-active-positions). Write $l$ for the number of omitted indicators, $c$ for shared primes retained twice. We have $c+l\ge\ell$ and $v=12-c-l$ distinct retained primes. Compatible terms have mass $O(H^{-l}(H^{-v}+X^{-1}))$.

For $v\le7$, $H^v\le X$. Choose the first tuple and the new labels of the second freely. Each doubly retained shared prime forces one label. Charging the others at the cap gives exponent $-(1-\rho)(\ell-c)-\alpha\ell<0$ in $H$ after normalization. For $v\ge8$, fix the first tuple and the second labels on $k=\min(c,6-\ell)$ doubly retained primes. The product of the new primes is fixed modulo their product, so there are $O(H^{6-\ell-k})$ new products, each factoring uniquely into its positions. Charge all six second labels at the cap, including the $k$ already chosen. The resulting normalized bound is
$$
 O(X^{-1}H^{12-\ell-k-l+6\rho-6\alpha}).
$$
Here $\ell+k+l\ge6$ and $a(6+6\rho-6\alpha)<1$. Thus these pairs have a power saving after summing the numerators within each denominator.

## Bands and the remaining question

At $j=5,6$ remove numerators in the respective intervals $|t|\le X^{0.295},X^{0.155}$. Indeed Jensen first averages over $r$, and the proof of [the product estimate (3)](../large/high/spectral.md#2-arithmetic-of-the-local-differences) works for six positions as well. In a band of length $T$ a single error factor has mean square $\ll (1+H^2/T)H^{-1-\alpha+2\rho}$. Bound two error factors by Cauchy and any others by $O(H^\rho)$. This bounds the normalized product average by a constant for $T\ge H^{1+j\rho-\alpha}$. The normalized coefficient energy times the full spacing cost is then $\ll T H^{j(1-\alpha)}/X$, a power saving at both cutoffs. For $j=6$ the shared-prime estimate survives this removal by grouping over shared divisors of sizes $s=3,\ldots,6$, applying the squared triangle inequality to each group and using
$$
 1_{\ell\ge3}=\sum_{s=3}^6(-1)^{s-3}\binom{s-1}{2}\binom{\ell}{s}.
$$
Each frequency enters boundedly many groups and the removed part already saves a power at full spacing.

**Open test.** For each remaining $J$ sum over ordered pairs of retained fractions in that subset with $0<|\Delta|<1/X$ modulo one. At five active positions allow zero or one common prime, at six allow zero, one or two. It suffices to show that the positive part of
$$
 \sum_J\sum_{\rm pairs}(1-X|\Delta|)
 \operatorname{Re}\!\left(c_J(q,t)\overline{c_J(q',t')}
 e^{2\pi i\lfloor3X/2\rfloor\Delta}\right)
$$
is $o(M^2/\log X)$. Indeed the sum of squared norms of the individual active pieces then has that bound, and there are boundedly many pieces. Chebyshev leaves $o(X/\log X)$ exceptions to $F(n)\ge M/2$. This would place many hits above $5/6$. The [elementary ceiling](../../../../literature/where-to-go-next.md) still caps this particular family's dyadic reciprocal mass at $O(X^{0.001269})$. This makes it a test of cancellation in the new range. Reaching exponent one requires a much larger family.
