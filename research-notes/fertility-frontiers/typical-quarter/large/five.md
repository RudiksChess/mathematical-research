# Five prime factors beyond four fifths

**Rudik Rompich · conditional reduction**

**Update.** The [projection argument](projections/README.md) gives a different sufficient route at a smaller exponent using only the prime placement estimate. The determinant route below remains open.

This construction addresses the region left by the [new upper estimate](upper.md). It gives a supply of integer hits with $b\asymp X^{0.805}$ and branches that differ even as unlabelled trees. We give two precise sufficient tests to turn them into many **distinct prime offsets**. Neither test is established. Even success would show existence of such witnesses, with a small lower bound on alternative prefix counts. It would leave the typical quarter open.

## 1. Preventing erasure of the constructed branches

Modify the [two-root construction](../audit/distinct.md). Start with its same two odd coprime units. At each stage form the ordinary product of the two roots, and also the product of those roots with a third child $12$ of count two and derivative five. In both products the count $h$ and derivative $d$ are coprime by reduction at each factor. In each case put $N=2he-d(d+h)$, with $e$ the second coefficient. Then $N\ne0$ since $N\equiv-d^2\bmod h$. Choose a tight shift $s\ge2$ followed by an ordinary lift. The new count $q$ and derivative $d'$ obey
$$
 q=d+sh,\qquad 2h d'=q^2+3hq+N.
$$
Avoid the prime divisors of $2N$ and of $2\cdot5\cdot11\cdot13\cdot19$ in $q$, and for the second product also avoid the prime divisors of the first new count. At primes dividing $h$ coprimality is automatic. These choices give odd coprime units again.

As in the [balanced case](../audit/balanced.md), a polylogarithmic shift suffices by the elementary sieve. Indeed each input product has length $O(h)$ by the spare length bound on each root, so $|N|\ll h^4$ by the [cut coefficient estimate](../../round9/transfer.md). There are $O(\log h)$ exclusion primes. For clarity, if $l_j$ is the larger log count and $R_j$ the larger word length, then $l_{j+1}\le4l_j+O(1)$ first, and $R_{j+1}\le2R_j+(1+l_j)^{O(1)}$. Thus $R_j\le\exp(O(j+1))$. Using $d/h\ll R_j+1$ now gives $l_{j+1}\le2l_j+O(j+1)$. The smaller log count at least doubles, so both log counts are comparable to $2^j$.

In the complete spare tree, including small vertices, the two new roots have arities two and three. They differ even after forgetting **all** labels. Thus each of their large children survives [pattern deletion](patterns.md) at every stage after the first. The initial seeds also have different shapes, as checked from the actual words in [the marker test](markers.py). Even discarding the bottom layer would leave a complete binary tree of depth $j-1$ on large vertices.

For a final marker prime in $(Q,2Q]$ choose the last level with both counts below $Q^{1/5}$, so each has $\gg\log Q$ leaves. Take one root and join it to the first $i$ of the five fixed small spare units with counts $2,5,11,13,19$, for $i=1,\dots,5$. See the [explicit words](markers.txt). The resulting product is a unit of count $O(Q^{1/5})$. The [same prime estimate](../audit/balanced.md#3-passing-to-prime-counts) then supplies exponentially many choices in $\log Q$ for a prime count after one more shift and lift, omitting the $O(1)$ primes dividing $2N$. This marker has arity $i+1$.

Use the order-two records of the [reviewed descent](review.md#63-finite-schedule-and-strict-margins). The representative ends with an ordinary lift above another ordinary lift with only tight padding in between, so its root has arity one. Take $Q=2^{0.00001 L}$ and choose one marker prime missing from counts carrying at least half the reciprocal mass by the [averaging argument](../audit/balanced.md#4-keeping-the-lower-exponent-with-a-deep-subtree). Multiply by that same marker throughout the retained family. It cancels when testing equality of normalized records. Counts and the first two coefficients obey the bounds in the [placement argument](../audit/inputs.md#3-prime-distribution-and-collisions) with $A=2.72182$, since marker length is $O(Q)$, its derivative divided by count is $O(Q)$ and its second coefficient divided by count is $O(Q^2)$. Its contribution to $N$ is controlled by the same bounds. With $s_0=0.29818$ and $Y=5.742$ we have $2A+s_0<Y$ and $0.05192Y<s_0$. This yields, under those inputs, at least $H^{1+0.05192}$ labels at prime counts in $(H,2H]$ for each sufficiently large $H$, separately for each $i$. Here a label specifies the prime and a distinct nonzero derivative residue, with a chosen word.

The last prime lift gives a root with two children, of arities $1$ and $i+1$. The marker survives. The five types of label words differ as unlabelled trees by the child arities at the root. Thus when we join one of each, all five survive even a comparison of unlabelled trees. We need only the markers to survive further down. This arrangement also prevents deletion by equal counts along each path to the markers, by the coprimality conditions.

## 2. Where prime placement and collisions remain open

Put $a=0.161$, $\alpha=0.05192$, $H=X^a$. For each $i$ take a pool of $\lfloor H^{1+\alpha}\rfloor$ labels of type $i$ in the prime interval $(3^iH,2\cdot3^iH]$. The intervals are disjoint. Each tuple $u$ of five labels gives a product with count $b_u$, derivative $D_u$, second coefficient $E_u$ and invariant $N_u=2b_u E_u-D_u(D_u+b_u)$. Then
$$
 b_u\asymp X^{0.805},\qquad D_u/b_u=O(H),\qquad
 M=\sum_u b_u^{-1}\asymp X^\gamma,\quad\gamma=5a\alpha=0.0417956 .
$$
As in the [two-factor calculation](arithmetic.md), each hit $X<n\le2X$, $n\equiv D_u\bmod b_u$ has legal padding $(n-D_u)/b_u\asymp X^{0.195}$, since $0.195>a$. It has $b_u>n^{4/5}$ eventually. At odd $n$ the offset satisfies $2b_u A_u(n)\equiv N_u\bmod n$. Both $D_u$ and $N_u$ are units modulo $b_u$ and $(b_u,D_u\bmod b_u)$ identifies $u$.

For ordered pairs $u,v$ let $k$ count positions with different **primes**. Let $I_{uv}$ count common hits, and $T=\lfloor2X\rfloor-\lfloor X\rfloor$. If $k\ge2$, the period is $\asymp H^{5+k}\gg X^{1.127}$, so $I_{uv}\le1$. Define
$$
 R=\sum_{k\ge2}\left(I_{uv}-\frac{T}{b_u b_v}\right)
$$
where the sum includes every such ordered pair, even incompatible ones. Let $C$ count pairs with $k\ge2$ and a common hit $n$ satisfying
$$
 (n,2N_u N_v)=1,\qquad n\mid b_v N_u-b_u N_v.
$$
**Sufficient tests.** For some $0<\eta\le\gamma$ ask for
$$
 R_+=o(X M^2/\log X),\qquad C\ll X^{1+2\gamma-\eta}. \tag{1}
$$
They imply $\gg X^\eta/\log^2 X$ reciprocal mass of distinct prime offsets with the above geometry. These tests do not assume prime distribution for the final large moduli.

**Proof.** Write $F(n)$ for the number of hits. The first moment is $M+O(H^{5(1+\alpha)}/X)$. For $k=0$ only the diagonal can hit, contributing the first moment to the second. For $k=1$, fix $u$ and the one new label. At a shared prime $h$, the new derivative residue must satisfy
$$
 (b_v/h)d'_h\equiv (b_u/h)d_h\bmod h .
$$
This fixes at most one label at each shared prime. There are $O(H^{6(1+\alpha)})$ compatible pairs. Each has period $\asymp H^6=o(X)$ and contributes $O(H^{-6})$ to the averaged second moment. The sum is $O(H^{6\alpha})$. The independent terms for $k\le1$ are negligible as well. For each fixed tuple, sharing any prescribed prime costs a fraction $O(H^{-\alpha})$ of the choices since that prime has $O(H)$ possible labels. Thus
$$
 \frac{\mathbb E(F-M)^2}{M^2}
 =\frac{R}{TM^2}+O(H^{-\alpha}).
$$
By the first test and Cauchy–Schwarz against the primes we get $(1+o(1))M(\pi(2X)-\pi(X))$ prime hits. Zero offsets cost $O(H^{5(1+\alpha)})$ hits by the divisor test on $N_u\ne0$.

For $k=1$ the determinant is nonzero because $N_u/b_u$ and $N_v/b_v$ are reduced with distinct denominators. Thus equal offsets at prime hits cost $O(1)$ primes per compatible pair, or $O(H^{6(1+\alpha)})=o(XM/\log X)$ in total. All other off-diagonal nonzero collisions cost at most $C$. The [second Cauchy–Schwarz step](arithmetic.md#equal-offsets) proves the claim.

Under the [tilted upper estimate](upper.md) we can first discard any offset with an alternative prefix count $\le p^{13/150}$. Indeed its keys number $O(X^{(13/150)\sigma})$ at $\sigma<9/4$. Comparing reduced fractions as in [the two-factor argument](arithmetic.md#3-two-intermediate-conclusions) removes $O(H^{5(1+\alpha)}X^{(13/150)\sigma})$ prime hits. This is negligible since $5a+(13/150)(9/4)=1$. **This exclusion is far weaker than $p^{4/5}$.**

## 3. Falsification target

The [finite check](five.py) uses genuine short-word labels for the five-factor arithmetic, without asymptotic markers, and separately plants synthetic common hits at each possible distance. The [recorded results](five.txt) test the accounting, not the size of either error term. The [thinner construction](thin.md) deals with distances two and three at a smaller mass exponent. For the original exponent, stratify $R$ and $C$ by $k=2,3,4,5$ on growing pools. At $k=2$ three shared primes constrain the labels and the period already exceeds the interval. Bounding the savings from those congruences would be a first step toward (1). Even if both tests hold, this five-factor family has first-moment exponent only $\gamma$, far below one.
