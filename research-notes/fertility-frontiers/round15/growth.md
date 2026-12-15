# How much order pays for a power gain?

**Rudik Rompich · proof draft for review**

Let $C_j(Y)$ count distinct [normalized records](products.md#1-records-and-two-estimates) through order $j$ at counts $Y/2<H\le Y$. Use common hare and tortoise series of words with multiplicities at most two, length less than $2H$, a unique fresh final maximum over a nonempty positive prefix, and $\gcd(H,D)=1$. A record is counted once regardless of how many words realize it. Put $n=\log^*Y$.

**Claim.** There are absolute constants $\delta>0$ and $C>1$ such that for all large $Y$,
$$
 C_{\lceil C n\rceil}(Y)\ge Y^{1+\delta}. \tag{1}
$$
More generally, for integers $C\sqrt n\le j\le C n$,
$$
 C_j(Y)\ge Y^{1+\delta/\log(2Cn/j)}. \tag{2}
$$
Thus a fixed positive power gain holds at every order at least a fixed positive fraction of $\log^*Y$, with the power depending on the fraction. The distinction from the [fixed-order criterion](../round14/growth.md#1-higher-coefficients-and-bounded-orders-modulo-primes) is essential.

## 1. Placing mass in a dyadic interval

Suppose we have normalized order-$(j+1)$ records with unit linear residue, positive variance, log count and log degree at most $(\log Y)/10$, and mass $S$. Use one representative per class and suppose they belong to the common-series family of [products.md](products.md). Project by one ordinary lift so that $a=D+sH\in(Y/2,Y]$.

There are $\gg Y/(H\log^2Y)$ admissible shifts per input by the [elementary sieve](terminal.md#3-retaining-reciprocal-mass) avoiding primes of $2N$ outside $H$. Indeed $\log(2N)=O(\log Y)$ and the interval length is $\gg Y^{9/10}$. All shifts are at least two. For $j\ge2$, the [inverse theorem](../round12/inverse.md) applies with $x=R=Y^{1/10}$, since $a/H\ge Y^{9/10}/2$ and the right side of its size condition is at most $100Y^{1/5}$. Consequently the outputs are distinct at order $j$. They meet the required word and length conditions by the final lift. Summing proves
$$
 C_j(Y)\gg Y S/(\log Y)^2 . \tag{3}
$$

## 2. Choosing the starting mass

Take $C$ an integer larger than $100(C_0+1)$, with $C_0$ from [the product supply](products.md#3-promoting-the-product). For $C\sqrt n\le j\le C n$ set
$$
 G=\log(2Cn/j),\qquad U=c\log Y/G
$$
with $c>0$ a sufficiently small absolute constant. Use the same prescription with $G=1$ at $j=\lceil Cn\rceil$. At target $U$ the construction gives mass at least $e^U$ with order $k=C_0\log^* U\le C_0 n$, log count at most $L\ll U$ with $L\ge U$, and log degree at most $3L/k$. Thin to mass between $e^U$ and $e^U+1$.

If $k\le j+1$ these representatives remain distinct at order $j+1$. Otherwise set $q=j+1$, $b=\lfloor q/5\rfloor$, $D=\lceil(k-q)/b\rceil$, $K=q+Db$. Then $D\le6k/q+1\le q/64$ for large $Y$ by the choice of $C$. Also $K<k+b$ and $K\log\deg P\le4L$. Apply [one collision estimate](dense.md) at padded order $K$, exactly as in [the iteration proof](subpower.md#1-iterating-the-collision-estimate). All its size conditions hold since $k=O(n)$ and $U$ dominates every fixed power of $n$. This leaves mass $S\ge e^{U-o(U)}$ at order $j+1$ with both logarithmic bounds $O(L\log(2K/q))=O(UG)$, uniformly in $j$.

In either case we may take $c$ small enough that the bounds are at most $(\log Y)/10$. Equations (1) and (2) now follow from (3), since $\log\log Y=o(U)$ uniformly. No conclusion about residues alone follows by simply forgetting the higher coefficients.

## 3. Exact exponent in the restricted family at much higher order

For comparison, use only [restricted histories](../round14/pressure.md#1-statement) through count $Y$, without a lower cutoff. Allow either initial mode. Set $d=\lfloor\log_2Y\rfloor$. Every history has length at most $d$ since the initial count is at least two and every subsequent count ratio is at least two. At order $5d^2-2d+3$, [mixed reconstruction](rigidity.md) bounds the multiplicity of a class by
$$
 \sum_{r=1}^d(r+1)=d(d+3)/2.
$$
This proves that both the number of distinct normalized records and the number of distinct unit records in this restricted family have growth $Y^{\alpha+o(1)}$, with $\alpha$ the pressure exponent in [round fourteen](../round14/pressure.md). The upper bound uses all histories, the lower bound the coprime histories divided by the displayed multiplicity.

For a shorter remainder of length at most $r$ after a common prefix, the same argument as in [the earlier pair count](../round14/long.md) bounds matching ordered pairs by $O((r+1)^2(1+\log Y))$ times the total number of histories, when testing agreement at order $5r^2-2r+3$. Indeed choose the opposing history, one of its prefixes, the shorter length and the doubled count, with two choices of side. Thus the bound $Y^{\alpha+o(1)}$ now holds through the full logarithmic range of lengths.

These two growth statements concern different families. The supply in (1)–(2) uses products of independent words, which need not be restricted histories. The exponent $\alpha$ is not an asserted upper bound for that supply.

## 4. At order one and in the mixed rows

The final step of [the subpower proof](subpower.md#3-returning-to-the-row-problem) can be placed in **every** sufficiently large dyadic interval. For $A>1/(2\log 2)$ use $E=E_A(n)$ as there. Take $U=c_A\log Y/E$ with $c_A$ sufficiently small and enlarge the final upper bound $L_*$ to $(\log Y)/4$. This is allowed since $n(U)\le n$, and $L_*/U$ tends to infinity. The [last sieve and determinant argument](products.md#4-projecting-the-remaining-coefficients) then gives distinct order-one records with
$$
 Y/2<H\le Y,\qquad \Omega(H)\le4C_s,\qquad
 \sum_{\text{records}}1/H\ \ge\ e^{U/3}.
$$
Here $\Omega$ includes multiplicity, since every prime factor exceeds $\exp(L_*/C_s)$. In particular $C_1(Y)\ge(Y/2)e^{U/3}$. Because each count contributes at most unit mass, at least $e^{U/3}$ different counts occur.

There is also a consequence for the [reversed-maximum model](profile.md#5-relation-to-joint-hare-and-tortoise-counts). Fix either lower convention $g=1,2$. Write $\rho_b^*$ for the restricted density at top multiplicity three and $J_b^*$ for the restricted class count at any fixed top multiplicity at least four. Then
$$
 \sum_{Y/2<b\le Y}\rho_b^* \gg e^{U/3},\qquad
 \sum_{Y/2<b\le Y}J_b^*\ge (Y/2)e^{U/3}.
$$
For the first inequality apply (5) there only to the counts just constructed, for which $\tau(b)\le2^{4C_s}$. For the second, each distinct linear residue gives a distinct class at that count. This uses the prime-factor bound to preserve the available gain, since a loss of $Y^\epsilon$ for fixed $\epsilon>0$ would exceed it asymptotically.
