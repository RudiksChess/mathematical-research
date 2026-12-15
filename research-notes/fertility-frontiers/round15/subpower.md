# A loss smaller than every power of the iterated logarithm

**Rudik Rompich · Proof draft for review**

Let $n(x)=\log^*x$ count the natural logarithms needed to reach at most one, $R(X)=(\log X)^2/\log\log X$, and
$$
 A>\frac{1}{2\log 2},\qquad
 E_A(n)=\exp\!\left(A(1+\log\log(n+3))^2\right).
$$
The [unit inventory](../round14/growth.md) $W(y)$ sums, for each $2\le b\le y$, the number of distinct unit residues of the linear hare coefficient modulo hare count $b$, divided by $b$. The words have multiplicities at most two, length at most $2b$ and positive tortoise count. Let $V(y)$ be the same sum restricted to the common-series labels used in [the prime construction](../round12/frequency.md).

**Proposed theorem.** At all sufficiently large cutoffs
$$
 \log W(y)\ \ge\ \log V(y)\ \gg_A\ \frac{\log y}{E_A(n(y))}. \tag{1}
$$
For every fixed $B>0$, apart from $O_{A,B}(X/(\log X)^B)$ integers $m\le X$, the double-occurrence row $\mathcal J_m$ contains at least
$$
 \exp\!\left(c_{A,B}\frac{R(X)}{E_A(n(X))}\right) \tag{2}
$$
different tortoise counts each at least this large, for some $c_{A,B}>0$. They already arise with binary hare sum $m$ in the at-most-two construction. This includes a density-one set of primes by choosing $B>1$.

In particular one may use $(\log^* X)^\epsilon$ as denominator in (2) for any fixed $\epsilon>0$, since $(1+\log\log(n+3))^2=o(\log n)$. The threshold depends on $\epsilon$. The argument gives no fixed positive lower bound on the coefficient of $R(X)$.

## 1. Iterating the collision estimate

Start from [the recursive product](products.md#3-promoting-the-product) at target $U$. It supplies distinct normalized records of order $k_0=C_0 n(U)$ with mass at least $e^U$, count at most $e^{F(U)}$ and log degree at most $3F(U)/k_0$, with $U\le F(U)\ll U$. Here a record is a polynomial considered through its stated order at one, up to an integral power of $z$. Each contributes the reciprocal of its count. Keep one representative per record, with unit linear residue, positive variance and the common-series realization. Retain a subset of mass between $e^U$ and $e^U+1$ by stopping as soon as the target is reached.

Write $k$ for the current order and $L$ for the log count bound, initially $F(U)$. Maintain $k\log\deg P\le3L$. Stop when $k$ is below a sufficiently large fixed threshold. Otherwise use
$$
 q=\lceil 32\sqrt{k}\rceil,\quad b=\lfloor q/5\rfloor,\quad
 D=\lceil(k-q)/b\rceil,\quad K=q+Db .
$$
Then $k\le K<k+b$, $D\le6k/q+1\le q/64$ for sufficiently large $k$, and $q\le k/2$. The existing representatives remain distinct at the padded order $K$, and $K\log\deg P\le4L$. Also $L\ge U\ge(2k_0)^{23}$ for sufficiently large $U$. Thin before each stage to mass at most $e^U+1$ if necessary, retaining at least the smaller of $e^U$ and the current mass. This bounds the number of inputs by $e^L(e^U+1)\le e^{3L}$.

Apply [the sparse and dense suffix estimate](dense.md) with total order $K$ and the unit sieve. Keep the outputs that have no other path to their normalized order-$q$ record. Use
$$
 k'=q,\qquad L'=10000L\log(2K/q). \tag{3}
$$
By that estimate all outputs meet these bounds and $q\log\deg P_{\rm out}\le3000L\le3L'$. The mass retained is at least the input mass times $\exp(-O(K^8+K\log L))$. Indeed the discarded collision mass is at most $e^{-10L}$ times the input mass, negligible compared with the fraction retained by the sieve. Ordinary lifts preserve the common-series and positivity conditions. This proves all inductive estimates.

## 2. Cost of the order reductions

Write $k_i$ for the consecutive orders and $a=\log 2$. Until termination
$$
 \log k_i=2^{-i}\log k_0+O(1),
$$
since $\sqrt{k}\le q\le33\sqrt{k}$ and the recurrence on logarithms contracts by half. The number $s$ of reductions is $(\log\log k_0)/a+O(1)$, taking the stopping threshold above the absolute rounding error in logarithmic coordinates. More explicitly one can use error at most $2\log 33$, compare with the threshold at $s$ and $s-1$, and use the lower bound without rounding at $s$. Thus
$$
 \begin{aligned}
 \log(L_s/L_0)&\le\sum_{i<s}(\log\log k_i+O(1))\\
 &\le s\log\log k_0-a s(s-1)/2+O(s)\\
 &=\frac{(\log\log k_0)^2}{2a}+O(\log\log k_0).
 \end{aligned}
$$
For the second line the unrounded log order is bounded below by a fixed positive constant at every nonterminal stage. Since $k_0=C_0n(U)$, the bound gives $L_s\ll_A U E_A(n(U))$. The total log mass loss is $O(k_0^8+k_0\log L_s)=o(U)$ by geometric decrease. Thinning cannot worsen the resulting lower bound $e^{U-o(U)}$, which never exceeds $e^U$ during the induction.

## 3. Returning to the row problem

A bounded number of [single-step projections](products.md#4-projecting-the-remaining-coefficients) brings the order down to two. As in [the bounded-order finish](terminal.md#4-total-cost-and-final-projection), this costs a bounded factor in the log size bounds and $o(U)$ in log mass. Enlarge both log bounds to
$$
 L_*=C_A U E_A(n(U))
$$
with a sufficiently large fixed $C_A$. The determinant projection in that same proof gives mass at least $e^{U/3}$ in distinct unit labels of count at most $\exp(4L_*)$, each with at most $4C_s$ prime divisors and with reciprocal sampling probability at most $e^{-U/3}$ of including any given prime. Here $C_s$ is the sieve constant of [products.md](products.md) and $L_*/U\to\infty$. All labels are obtained by a fresh last lift with a nonempty positive prefix. Their common cut polynomial has degree at most the count plus one because the sum of the exponents with multiplicity before the last lift equals its output count, and the maximum exponent increases by one in that lift.

Take $U=c_A\log y/E_A(n(y))$ with $4C_Ac_A\le1$. Monotonicity gives $4L_*\le\log y$, proving (1). For (2) take $U=3(B+8C_s+30)\log\log X$ and use [the outer second moment](products.md#5-from-the-inventory-to-prime-rows) with $\lfloor\log X/(400L_*)\rfloor$ factors. Its mass, prime, length and size hypotheses were just verified. The logarithms of both statistics are $\gg_B(\log X)^2/L_*$, proving (2) since $n(U)\le n(X)$. The [completion construction](../round8/construction.md) passes to double occurrences.

## 4. Limits of the conclusion

The estimate controls collisions for carefully separated, increasingly large shifts. It does not establish the [fixed finite alphabet estimate](../round14/orders.md). At each stage the logarithmic cost in (3) comes from summing reciprocal distances to the end. This is the price of allowing the first dense suffix to start anywhere. The proof pays for all original competitors separately at each possible suffix length. It gives no obstruction to a more economical simultaneous argument. The [fixed-power criterion](../round14/growth.md), its typical-row consequences with a fixed positive coefficient, and the unconditional quarter remain open.

For a precise limitation on changing only the scales, see [the disjoint intervals argument](dense.md#8-a-limitation-of-the-two-estimates). It explains why terminal runs of zero count differences deserve a separate arithmetic estimate.
