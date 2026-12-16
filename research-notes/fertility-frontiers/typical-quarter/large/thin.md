# Eliminating distances two and three by limiting labels per prime

**Rudik Rompich · conditional reduction**

**Update.** The [projection argument](projections/README.md) gives a different sufficient route at a smaller exponent using only the prime placement estimate. The determinant route below remains open.

In the [five-factor argument](five.md) one can trade some reciprocal mass for an upper bound on the number of labels at each prime. At the smaller exponent $\gamma=0.0029946$ this leaves **only distances four and five** in both tests. Distance four means a single shared prime. The disjoint pairs have distance five. The bounds required at these two distances remain open.

## 1. A cap from the prime placement step

Keep $a=0.161$, $H=X^a$ and the five marker types. In pool $i$ put $H_i=3^iH$ and use $L=(\log_2 H_i)/Y$ with a larger fixed $Y$ in [the construction of labels](five.md#1-preventing-erasure-of-the-constructed-branches). Use the same input hypotheses as there. After attaching the marker we have counts at most $2^{AL}$ for $A=2.72182$ and can greedily thin the input records to reciprocal mass in $[2^{s_0L},2^{s_0L}+1]$, $s_0=0.29818$. In particular there are at most
$$
 2^{AL}(2^{s_0L}+1)\ll H_i^e,\qquad e=(A+s_0)/Y=3.02/Y
$$
records. For a fixed prime in $(H_i,2H_i]$ each record has at most one shift giving that prime, so the same bound applies to the number of labels at that prime.

The [placement and collision proof](../audit/inputs.md#3-prime-distribution-and-collisions) still gives $\gg H_i^{1+s_0/Y}/\log H_i$ distinct labels since $Y>2A+s_0$. Fix $\alpha<s_0/Y$ and choose $\lfloor H^{1+\alpha}\rfloor$ of them in each pool. Because $1\le i\le5$ is fixed, the per-prime cap is $O(H^e)$ throughout. The count scales, legality of shifts and survival of the five marked branches are unchanged. As before $M\asymp X^\gamma$ with $\gamma=5a\alpha$.

## 2. Solving for the product of replacements

For an ordered pair of tuples $u,v$ let $k$ count the positions at which the primes differ. Fix $u$ and the $k$ positions. Write $P$ for the product of primes of $u$ at those positions and $P'$ for the corresponding product from $v$. If there is a common hit, every shared prime $h$ imposes
$$
 P'd'_h\equiv P d_h\pmod h .
$$
This follows from the derivative congruences after cancellation of the other shared primes. All local derivative residues are units.

Put $r=\min(k,5-k)$. Select $r$ shared primes and choose their new labels, in $O(H^{re})$ ways. CRT fixes $P'$ modulo their product, which is $\asymp H^r$. As $P'\ll H^k$, there are $O(H^{k-r})$ possibilities, including the case $k=r$ where the fixed ratios between prime intervals affect only the implicit constant. Unique factorization and disjointness of the intervals assign each possible product to at most one tuple of replacement primes. At these primes choose labels in $O(H^{ke})$ ways. All remaining shared labels are now forced by the congruences. The number of compatible ordered pairs is therefore
$$
 O\left(H^{5(1+\alpha)+k-r+(k+r)e}\right). \tag{1}
$$
In particular the extra exponent above the tuple count is $4e$ for $k=2$ and $1+5e$ for $k=3$.

## 3. Consequences for both tests

Choose $Y=80$, $\alpha=0.00372$. Then $80\alpha=0.2976<s_0$, $e=0.03775$ and $\gamma=0.0029946$. The powers of $X$ in (1) are
$$
 \begin{aligned}
 k=2\colon\quad &0.805+\gamma+0.161(4e)=0.8323056,\\
 k=3\colon\quad &0.805+\gamma+0.161(1+5e)=0.99938335 .
 \end{aligned}
$$
Each pair at these distances has at most one hit since the period is $\asymp H^{5+k}>X$ eventually. Thus even before any determinant test the total of their common hits is $O(X^{0.99938335})=o(XM/\log X)$. This bounds their contribution to $C$ and the positive part of their contribution to $R$. For the subtracted independent densities, sharing one specified prime already costs a fraction $O(H^{e-1-\alpha})$ of the second tuples. Hence the sum of these densities times $T$ over both distances is $O(XM^2 H^{e-1-\alpha})=o(XM^2/\log X)$ as well.

Define $R_{\ge4},C_{\ge4}$ by restricting the [two sums](five.md#2-where-prime-placement-and-collisions-remain-open) to $k\ge4$. It now suffices to establish
$$
 \max(0,R_{\ge4})=o(XM^2/\log X),\qquad
 C_{\ge4}\ll X^{1+2\gamma-\eta},\qquad 0<\eta\le0.0029946 .
$$
The same lower bound $\gg X^\eta/\log^2 X$ would follow for the reciprocal mass of distinct prime offsets with these witnesses. The alternative-prefix deletion in that argument also applies. For rough integer hits, the elementary sieve uses a smaller cutoff, for example $X^{0.0002}$ since $810(0.0002)<0.195$. With this adjustment the collision test alone suffices on those integers, by the [two-factor reasoning](arithmetic.md#3-two-intermediate-conclusions).

A less severe trade is $Y=10$, $\alpha=0.0298$, $e=0.302$ and $\gamma=0.023989$. Then the distance-two exponent is $0.999488+\gamma<1+\gamma$, so **distance two alone** can be removed from both tests with this larger mass exponent. Neither choice eliminates a distance at the original $\gamma=0.0417956$.
