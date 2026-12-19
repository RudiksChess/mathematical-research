# Which pairs of high frequencies can still matter?

**Rudik Rompich · proposed sufficient condition**

Use the [thinned pools](../thin.md), with $a=0.161$, $H=X^a$, $\alpha=0.00372$, $\rho=0.03775$. We need a lower bound for the number of prime rows with many hits. The [earlier test](../projections/sieve.md) asks for a small mean square of the hit count $F(n)$ about $M\asymp H^{5\alpha}$.

Here is one **sufficient** estimate entirely in terms of pairs of reduced fractions. It uses the [local Fourier coefficients](spectral.md) $c_J(q,t)$ with $J$ the active positions. Treat each of the five choices $|J|=4$ and the one choice $|J|=5$ separately. Let $\mathcal H_J$ consist of the reduced frequencies left after removing the [bands](spectral.md) and [rational neighborhoods](arcs.md). In fact any removed set with the same small coefficient energy bound works. Both partners in a pair must belong to the same $\mathcal H_J$.

Put $N=\lfloor3X/2\rfloor$, $e(x)=\exp(2\pi i x)$ and let $\Delta$ be the signed representative of $t/q-t'/q'$ in $[-1/2,1/2)$. In the following sum keep only pairs with $0<|\Delta|<1/X$ and the indicated denominator conditions.

| Active positions | Required pairs |
|---|---|
| Four | $\gcd(q,q')=1$ |
| Five | $\gcd(q,q')=1$ or a single prime |

Set
$$
 R_{\rm near}=\sum_J\sum_{\rm required}
 (1-X|\Delta|)\operatorname{Re}\left(
 c_J(q,t)\overline{c_J(q',t')}\,e(N\Delta)\right). \tag{1}
$$
The pairs are ordered. It suffices to show
$$
 \max(0,R_{\rm near})=o(M^2/\log X). \tag{2}
$$
Only a signed estimate is requested. We do not claim (2), nor do we require that the sum of absolute values be small. In particular the discarded shared-denominator contributions below are estimated in aggregate. This argument does not assume a prime-distribution theorem at modulus $X^{0.805}$.

## 1. A positive weight localizes the differences exactly

Use all integers with the probability weights
$$
 w(n)=X^{-1}\left(\frac{\sin(\pi(n-N)/X)}{\pi(n-N)/X}\right)^2,
$$
using the continuous value at $n=N$. These weights are $\gg1/X$ on $(X,2X]$ for large $X$, and
$$
 \sum_{n\in\mathbb Z}w(n)e(n\theta)=e(N\theta)(1-X\|\theta\|)_+.
$$
Indeed the triangle function on the circle is $X$ times the convolution of the indicator of $[-1/(2X),1/(2X)]$ with itself. Its absolutely summable Fourier coefficients give this identity, including normalization at zero. This is related to [Gallagher-type short-interval estimates](https://arxiv.org/abs/1411.1739). We use the exact kernel here.

Write $\|P\|_w^2=\sum_n w(n)|P(n)|^2$. On a set of frequencies with circular spacing $\delta$, this norm squared costs $O(1+1/(X\delta))$ times the sum of coefficient squares. In the expansion each row of the kernel has at most $1+2/(X\delta)$ nonzero entries of modulus at most one. Apply $2|uv|\le |u|^2+|v|^2$. Also the mass of one class modulo $L$ is $O(1/L+1/X)$ by expanding its indicator into the $L$ additive characters and counting those within $1/X$ of zero.

The [previous bounds](../projections/sieve.md#2-all-denominators-with-at-most-three-primes) for $j=|J|\le3$ and the [new numerator estimates](spectral.md) carry over directly by the spacing estimate. Put $Q=H^j$. In particular, for the removed part $\mathcal L_J$ with $j=4,5$ we use
$$
 (1+Q^2/X)\sum_{(q,t)\in\mathcal L_J}|c_J(q,t)|^2=o(M^2/\log X). \tag{3}
$$

## 2. Shared factors for four active positions

Fix $J$ and group the retained frequencies by divisibility of $q$ by a prime $h$. Within a group the spacing is $\gg H/Q^2$, since $h$ divides every cross-determinant, also after adding a multiple of $qq'$. A frequency belongs to four groups. The absolute sum of the kernel contributions for **all** pairs sharing a prime, including diagonal pairs, is therefore
$$
 \ll (1+H^7/X)\sum_{q,t}|c_J(q,t)|^2.
$$
At the full length $T\asymp H^4$, the [passive-prime estimate, equations (1) and (5)](spectral.md) bounds the sum of squares divided by $M^2$ by
$$
 O\left(H^{-4\alpha}(H^{-1+\rho-\alpha}+H^{-2+4\rho-2\alpha})\right).
$$
The leading power after the spacing loss is $X^{a(6+\rho-5\alpha)-1}$, a power saving. This leaves only disjoint denominators in this part. Using just spacing $Q^{-2}$ would fail.

## 3. At least two shared primes for five active positions

We first keep **all** primitive numerators of each five-prime denominator $q$. Denote their contribution by $P_q(n)$. Before aggregating over the labels of $q$, each tuple $u$ of those labels contributes exactly
$$
 \prod_{h\mid q,\ h\ {\rm prime}}
 \left(\mathbf 1_{n\equiv(q/h)d_h\bmod h}-\frac1h\right). \tag{4}
$$
Indeed the product removes the zero character separately at every prime. The remaining CRT characters are precisely the primitive frequencies. This identity uses the **full** product $q/h$ even when some indicators are omitted in the expansion.

Consider an ordered pair $q,q'$ sharing $\ell\ge2$ primes. Expand (4) twice. For a pair of masks let $l$ denote the number of omitted indicators among the ten, and $c$ the number of common primes at which both indicators are retained. Thus $c+l\ge\ell$ and the union of retained primes has size $v=10-l-c$. The coefficient costs $O(H^{-l})$. Incompatible congruences contribute zero. The other terms have mass $O(H^{-v}+X^{-1})$ by Section 1. All mask and position choices have bounded multiplicity.

* If $v\le6$, then $H^v\le X$. After the first tuple, choose the $5-\ell$ new labels of the second tuple freely. At each of the $c$ common retained primes the second label is forced, because all the primes are now known. Each other shared prime has $O(H^\rho)$ choices. The resulting bound on the sum, divided by $M^2$, is
$$
 \ll H^{(10-\ell)(1+\alpha)+(\ell-c)\rho+c-10-10\alpha}
 =H^{-(1-\rho)(\ell-c)-\ell\alpha}.
$$

* If $v\ge7$, then $\ell=2$ or $3$. Fix the first tuple. At $r=\min(c,5-\ell)$ doubly retained shared primes choose the second labels. Their congruences determine the product of the new primes modulo a number of size $\asymp H^r$, by the [replacement product argument](../thin.md#2-solving-for-the-product-of-replacements). There are $O(H^{5-\ell-r})$ choices of product. It determines the new primes because the pools are disjoint. Charging even the remaining labels at the cap gives total bound
$$
 \ll X^{-1} H^{5(1+\alpha)+5-\ell-r+5\rho-l}.
$$
Here $\ell+r+l\ge4$ since $c+l\ge\ell$ and $\ell\in\{2,3\}$. The bound is at most $X^{-1}H^{6+5\alpha+5\rho}$, already a negative power of $X$ before normalizing.

This proves a power saving even for the sum of the absolute values of $\langle P_q,P_{q'}\rangle_w$ over denominators sharing at least two primes. The assertion takes absolute values **after** summing the primitive numerators within each denominator.

## 4. Removing frequencies without losing the shared-factor saving

For $j=5$ and $2\le s\le5$, put
$$
 B_s(P)=\sum_{g}\left\|\sum_{q:g\mid q}P_q\right\|_w^2,
$$
where $g$ ranges over products of $s$ distinct pool primes. A pair with $\ell$ shared primes occurs $\binom{\ell}{s}$ times. Section 3 therefore gives $B_s(P)=o(M^2/\log X)$. For the removed polynomial $L_q$ the same conclusion follows by (3) and the spacing $Q^{-2}$, since each frequency enters at most $\binom5s$ groups. The inequality $B_s(P-L)\le2B_s(P)+2B_s(L)$ passes this to the remaining frequencies. The identity
$$
 \mathbf 1_{\ell\ge2}=\sum_{s=2}^5(-1)^s(s-1)\binom{\ell}{s}
$$
now removes exactly the aggregate with two or more shared primes. This step avoids treating a truncated sum as a full Ramanujan sum.

Finally, two distinct primitive numerators with the same denominator have distance at least $1/q>1/X$ eventually. By Sections 1–4 the sum of the six remaining squared norms equals (1) up to $o(M^2/\log X)$. Condition (2) makes this sum small, hence the combined squared norm is small by Cauchy–Schwarz. Adding the removed terms and restricting to $(X,2X]$ proves [the sufficient variance estimate](../projections/README.md#3-consequences-for-prime-placement). Consequently the proposed five-pool method would give reciprocal mass $\gg X^{0.0017112}/\log X$ under its label supply assumptions.

## 5. The remaining sums in integer form

Put $g=(q,q')$, $A=q/g$, $B=q'/g$. Then $k=gAB\Delta$ is a nonzero integer with $|k|<gAB/X$. For fixed $k$, reduction gives $t\equiv k\bar B\bmod A$ and $t'\equiv-k\bar A\bmod B$. There are at most $g$ lifts modulo the full denominators, since a choice of $t$ fixes $t'$ via the difference. For disjoint denominators there is at most one. The respective upper scales for $|k|$ are $X^{0.288}$ (four, disjoint), $X^{0.449}$ (five, one shared), and $X^{0.61}$ (five, disjoint), up to constants. The next issue is cancellation of the factored label phases in these short determinant sums. These exponents describe lengths of sums, not savings.
