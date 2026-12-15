# A single iterated logarithm in the denominator

**Rudik Rompich · proof draft for review**

For $x>1$ use $n(x)=\log^*x$, the number of natural logarithms needed to reach at most one. Write $R(x)=\log^2x/\log\log x$. For each $b\ge2$ count the distinct unit residues $D_H\bmod b$ realized at hare count $b$ and positive tortoise count by words of multiplicities at most two and length at most $2b$. Summing these numbers divided by $b$ for $b\le y$ gives the [inventory](../round10/residues.md) $W(y)$.

**Theorem.** For all sufficiently large $y$,
$$
 \log W(y)\gg\frac{\log y}{n(y)}. \tag{1}
$$
For each fixed $B>0$, apart from $O_B(X/(\log X)^B)$ integers $m\le X$, the double-occurrence row $\mathcal J_m$ contains at least
$$
 \exp\left(c_B\frac{R(X)}{n(X)}\right) \tag{2}
$$
different values each at least this large, for some $c_B>0$. These values already occur as tortoise counts for words of multiplicities at most two with positive hare count and binary hare sum $m$. Taking $B>1$ gives the density-one prime conclusion by the prime number theorem.

The previous [round twelve bound](../round12/typical.md) had denominator $2^{n(X)}$. This proof reduces it to $n(X)$. It still falls short of a fixed positive constant times $R(X)$. The estimates use no assumption on zeros of Dirichlet $L$-functions.

## 1. From many coefficients to a bounded number

Use the high-order supply proved in [products.md, Sections 1–3](products.md#3-promoting-the-product). At log mass target $U$ this gives unit records of mass at least $e^U$ (one reciprocal count per record) distinguished at normalized order $k_0=C_0 n(U)$. Their counts are at most $e^{F(U)}$ and degrees at most $\exp(3F(U)/k_0)$ for $U\le F(U)\le AU$. All representatives are nonmonomial polynomials with nonnegative coefficients and are common to both maps.

We prove a general terminal estimate. Starting at order $k_0$ with log count and log degree bounds $L_0=F(U)$ and $r_0=3F(U)/k_0$, reach bounded order with log count bound
$$
 O\big(k_0(L_0+k_0r_0)\big)=O(U n(U))
$$
while retaining mass $e^{U-o(U)}$. We always keep one representative per normalized class. At a current order $k$ write $L,r$ for the two log bounds. Assume $k$ is above a sufficiently large absolute threshold $k_*$. Set
$$
 q=\lceil k^{2/3}\rceil,\quad b=\lfloor q/5\rfloor,\quad
 D=\lceil (k-q)/b\rceil,\quad K=q+Db .
$$
Then $k\le K<k+b$, $D=O(k^{1/3})\le q^{3/5}\le q/64$ and $D/q=O(k^{-1/3})$. We may use the representatives as distinct records of order $K$ since agreement at higher order implies agreement at lower order. In the [position recovery](positions.md) and [matrix estimates](matrix.md) use $K$ for the total order denoted by $k$ there.

Choose
$$
 \log M=\frac{L+Kr}{q}+K^{21},\qquad M_j=M^{(1+32/q)^{j-1}}\quad(1\le j\le D).
$$
All size conditions hold since $1-1/(1+32/q)\ge16/q$ for large $q$ and $\log M_D=(1+O(D/q))\log M$. In particular $r\le(1-16/q)\log M$ since $q/K\to0$, and $(q+1)\log M>L+Kr+K^9$. Choose the [simultaneous intervals](matrix.md#1-a-simultaneous-choice-of-intervals) for these $D$ blocks of $b$ shifts each. The following chain explains where the savings arise.

1. From normalized agreement through order $q$, [the position argument](positions.md#3-a-local-comparison-under-approximate-agreement) forces exact terminal agreement through that order, equality of every shift except possibly the first, and first-shift difference at most $e^{O(K^5)}e^r$. Its induction uses [the earlier moment estimate](matrix.md#3-the-earlier-moments) on the entire recovered tail.
2. The [integer recovery step](matrix.md#4-exact-mass-recovery-at-the-end) applies with $x=e^L$ and support bound $e^r$. This recovers every removed count, then the normalized input of order $K$, then the first shift. Thus **all** candidate sequences from all representatives give distinct order-$q$ outputs.
3. As each block uses shifts of scale $M_j$ and at most $K$ operations are made, every intermediate degree and count ratio is at most $6K M_D$. Use the new log bounds
$$
 r'=\log(6K M_D),\qquad L'=L+(K-q)r',\qquad k'=q . \tag{3}
$$

## 2. Controlling the cost over all stages

Put $P=L+kr$. By (3),
$$
 \frac{L'+qr'}{k}
 =\frac{L+K r'}{k}
 \le \frac{1+O(k^{-1/3})}{q}P+O(k^{21}).
$$
Indeed $K/k=1+O(k^{-1/3})$, $D/q=O(k^{-1/3})$ and the extra $L/k$ is absorbed because $q/k=O(k^{-1/3})$. Equivalently the quantity $kP$ is multiplied by at most $1+O(k^{-1/3})$ and increased by at most $O(k^{23})$ in one stage. For $k>k_*$ we have $q\le k/2$, so $\sum k^{-1/3}$ is bounded uniformly by reading backwards. The product of the multiplicative factors is bounded and the sum of the additive errors is $O(k_0^{23})=o(U)$. Thus
$$
 k(L+kr)\ll k_0(L_0+k_0 r_0)+o(U)
$$
at every stage. In particular all log counts and log degrees stay below $O(U n(U))$. Terminate when $k\le k_*$ at an order at least two.

## 3. Coprimality and mass

In each chosen interval keep every shift giving a unit output. To preserve the estimates it matters that the scale varies along the sequence. At block $j$ each degree and count ratio **up to and including that block** is at most $6K M_j$. Each shift interval has length at least $J_j=M_j\exp(-K^7)$, and $\log J_j\gg L/q$ since $\log M\ge K^{21}+L/q$. For a nonmonomial parent of count $h$ and linear coefficient $D_H$ use its positive variance invariant $N$ as in [the ordinary lift formulas](products.md#1-records-and-two-estimates). Avoid the single residue $D_H+sh\equiv0\bmod p$ at primes $p\mid 2N$ outside $h$. Primes dividing $h$ cannot divide the child count. All ordinary lifts preserve the common-series and word hypotheses and nonmonomiality.

The [elementary sieve](terminal.md#3-retaining-reciprocal-mass) with end bound $L'$ gives $\gg J_j/(L')^2$ valid shifts on a subinterval of length $J_j$, since $\log(2N)=O(L')$, $L\ge U$, $L'\ll U n(U)$ and $\log J_j\gg\log^2 L'$. Thus each operation costs at most $O(K^7+\log L')$ in log mass. We count paths during a stage and invoke injectivity at its end. The total number of operations is $O(k_0)$ by geometric decrease and $K<2k$. Consequently the total log mass lost is $O(k_0^8+k_0\log(U k_0))=o(U)$. This proves the terminal estimate.

## 4. Inventory and typical rows

At the bounded order left over, use [the single-step and determinant projection](products.md#4-projecting-the-remaining-coefficients) as in [the bounded-order conclusion](terminal.md#4-total-cost-and-final-projection). A bounded number of updates takes the order down to two, with log mass $U-o(U)$ or more. Enlarge the final upper bound on log count and log degree to $L_*=C_2 U n(U)$ with a sufficiently large absolute constant $C_2$. The last projection there gives weight at least $e^{U/3}$ in distinct unit records through $\exp(4L_*)$ with at most $4C_s$ prime factors per count and inclusion probability at most $e^{-U/3}$ per prime. This uses $L_*/U\to\infty$.

Take $U=c\log y/n(y)$ with a sufficiently small absolute $c>0$. Then $4L_*\le\log y$, proving (1). To obtain (2) use $U=3(B+8C_s+30)\log\log X$ and [the outer second moment and variation](products.md#5-from-the-inventory-to-prime-rows) with $\lfloor\log X/(400L_*)\rfloor$ factors. The same size, weight, prime inclusion and common-series conditions hold. The resulting lower bound for both logarithms is $\gg_B (\log X)^2/L_*$, which implies (2) by $n(U)\le n(X)$. The passage to double-occurrence words is the [completion argument](../round8/construction.md).

## 5. Where the last factor enters

The recursive product can retain mass $e^U$ at log count cost $O(U)$, but the known construction needs order $k_0$ proportional to $n(U)$ to pay for ambiguity in individual factors. The final projection above costs $O(k_0)$ times the initial log scale. A bounded-order supply at constant cost, or a terminal projection retaining constant cost for these inputs, would suffice to remove the last loss. This is a description of the present proof. It gives no lower bound on the necessary cost of other projections.
