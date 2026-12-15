# A common-root obstruction for products with arbitrary local polynomials

**Rudik Rompich · Round seventeen · proof draft for review**

What information about the [original common-root test](../round16/barrier.md#2-a-test-that-would-bypass-both-charges) must an argument actually use? The product structure, size bounds, distinct normalized jets, unit condition and positivity of every coefficient on the support are insufficient together. We construct a counterexample to this **relaxation**. The local polynomials below are artificial. The original question on the recursively constructed words remains open.

## 1. A positive local polynomial with prescribed digits

Use $x=z-1$. Given $k\ge2$ set $m=16k$. Let $p$ be any prime larger than $100 k(2m)^{2k}$. There is a monic polynomial $P$ of count $p$ with positive integer coefficients at every degree from 2 to $D=mk+4$ and no others, for which $[x^i]P(1+x)$ can be assigned arbitrarily modulo $p$ for $1\le i\le k$. One may choose the targets sequentially, each depending on all previous choices.

For each order $i=1,\ldots,k$ in succession, add
$$
 z^2\left(a_i(z^m-1)^i+b_i(z-1)^i\right)
$$
where $a_i m^i+b_i$ is the required correction reduced to $[0,p)$, $0\le b_i<m^i$. This preserves all lower coefficients and the leading monomial. To keep all coefficients positive, reserve the possible decreases at their actual positions before making any corrections. Start with ones on the support and for each $i$ add the polynomial
$$
 z^2\left(\lfloor p/m^i\rfloor(z^m+1)^i+m^i(z+1)^i\right).
$$
Only after all reserves are present put the remaining mass at degree two. These reserves have total mass at most $2p/(m-2)+k(2m)^k<p/2$, and their degrees are below $D$. Use this initialization for all corrections. The binomial coefficients now dominate every possible decrease coefficient by coefficient. This proves the assertion.

## 2. Encoding a whole product

Use natural logarithms. Let $U\to\infty$, $k=C_0\log^* U$ rounded to an integer as in the test, $v=(\log U)^4$ and $r=\lceil 2U/v\rceil$. Choose $r$ distinct primes $p_i\in(e^v,2e^v]$ by the prime number theorem. Write $B=\prod_i p_i=\exp(2U+o(U))$. For the product $P=\prod_i P_i$ of the local polynomials of Section 1, the coefficient of order $j$ in $x$ takes the form
$$
 [x^j]P(1+x)=R_j+\sum_i (B/p_i)[x^j]P_i(1+x)
$$
where $R_j$ depends only on lower orders. Thus one may prescribe this coefficient **modulo $B$** arbitrarily by CRT, adapting the local digits at order $j$. The total degree is $D'=rD$ with $\log D'=O(\log U)$.

Prescribe order one to be 1 modulo $B$. At orders 2 through $k$ choose independently any residue in $[0,A)$ where
$$
 A=\lceil \exp(4U/(k-1))\rceil<B
$$
for large $U$. All factors are units by the product rule. There are at least $\exp(4U)$ different prescribed vectors. Write every actual order-$j$ coefficient as its prescribed residue plus $B$ times an integer quotient. The number of possible quotient lists is at most
$$
 \prod_{j=1}^k (1+(D')^j)=\exp(O(k^2\log U))=\exp(o(U))
$$
by nonnegativity. Keep a largest class with equal quotient lists and thin to $N=\lceil B e^U\rceil$ products. They have mass between $e^U$ and $e^U+1$, positive variance, identical counts and identical exact first coefficients. Their normalized order-$k$ records are distinct, since the aligning integer must be zero. All differences of their Taylor coefficients through order $k$ are bounded by $A$.

## 3. Every fixed parameter gives a large collision count

Put $J=\lfloor\exp(\sqrt U)\rfloor$ and choose any $k$ common ordinary shifts in $[0,3J]$, including the two test shifts. If the incoming coefficient differences through order $l$ are bounded by $E$, the lift
$$
 P\longmapsto (1+x)^2\big((1+x)^s P(1+x)-P(1)\big)/x
$$
gives differences through order $l-1$ bounded by $4(l+1)(1+3J)^l E$ by binomial expansion. Hence each of the last three counts varies over an interval of length at most
$$
 A(4(k+1))^k(1+3J)^{k(k+1)/2}=\exp(o(U)).
$$
There are only $\exp(o(U))$ different integer triples. Cauchy's inequality gives at least $N^2\exp(-o(U))$ ordered distinct pairs with exactly equal triples. For the original affine shifts take even just $t=1$. All those pairs have a common integer root at this single parameter. This exceeds $N\exp(U/2)$ exponentially for **every** choice of the original offsets.

The construction uses great freedom in the local order-$k$ digits. It gives no reason to expect such freedom in the particular history families. In fact each factor in the displayed construction has only polynomial degree in $k$ but count exponential in $v$. For comparison, an ordinary last lift from a nonzero polynomial with minimum exponent two has equal coefficients at degrees two and three. The artificial initialization puts especially large mass at degree two. A positive result for the original test must therefore use some further restriction. The [projection argument](roots.md#7-a-common-root-consequence-on-the-original-products) changes the available scales and controls a truncated count, so the example is consistent with that conclusion.

## 4. The obstruction survives a prescribed number of ordinary lifts

One can impose more of the shape of actual letters. In Section 1 replace the starting degree bound by $\exp(O(k\log k))$ and require each local factor to be the result of **$k$ ordinary zero-shift lifts** of a monic polynomial positive on its entire support from degree two up. The underlying polynomial is still artificial. This version in particular has the equality of the first two coefficients at the output and a genuine chain of reversals. Here is a direct verification.

Write $\mathcal L(P)=z^2(P-P(1))/(z-1)$ and $w_j=(\mathcal L^k z^j)(1)$. For any $h\ge k$,
$$
 \mathcal L^k(z^2(z^m-1)^h)=z^{2+2k}\frac{(z^m-1)^h}{(z-1)^k}
$$
since each preceding evaluation vanishes. In particular $\sum_{l=0}^k(-1)^{k-l}\binom kl w_{2+l}=1$ by taking $h=k,m=1$. Also $w_j\le(D+k)^k$ for $2\le j\le D$ by bounding each count ratio by the current degree.

Put $m=(100k)^{3k}$, $D=2km+4$ and take any prime $p>m^{10k}$, which holds eventually in Section 2. Start the **input** with one at degrees 2 through $D$, add $w_2 z^2(z+1)^k$, and add the reserves
$$
 z^2\left(\lfloor p/m^{k+i}\rfloor(z^m+1)^{k+i}
                +m^{k+i}(z+1)^{k+i}\right)
 \quad (1\le i\le k).
$$
All added terms are below degree $D$. The count after $k$ lifts at this point is at most
$$
 (4km)^k\left(D+(4km)^k2^k+k4^k(p/m^{k+1}+m^{2k})\right)<p/2.
$$
Indeed the coefficient of $p$ in this upper bound is at most $k(16k)^k/m$, and each remaining summand is below $m^{5k}$ for $k\ge2$. For the remaining count $A w_2+B$ with $0\le B<w_2$, add $A z^2+B z^2(z-1)^k$ to the input. The extra reserve at $2,\ldots,k+2$ handles the signed coefficients. This attains the count exactly.

To correct output order $i$, add the signed polynomial of Section 1 with exponents $k+i$ in place of $i$ and correction $a_i m^{k+i}+b_i$ reduced modulo $p$. The identity at the start of this section verifies the desired output coefficient and all lower orders. As before the reserves preserve positivity. Each lift on a positive polynomial with minimum degree two preserves monicity and positivity from degree two to the new degree. The increased product degree still has $k^2\log D'=o(U)$. Thus Sections 2–3 apply without changing their conclusion. In particular ruling out a bounded number of irregular final steps would not alone suffice for the relaxed problem.

## 5. How far the obstruction extends

A sharper estimate records the cost of all lifts at once. At one shift $s$ an incoming term $x^j$ produces the polynomial
$$
 \frac{(1+x)^{s+2}x^j-\mathbf1_{j=0}(1+x)^2}{x}.
$$
At output index $j+h-1\ge0$ the coefficient is between zero and $(3J+2)^h$ for $0\le s\le3J$, including $j=0$. For a path ending at zero after $l$ steps starting at $j$ the $h$'s sum to $l-j$. There are at most $4^k$ such paths for $l\le k$ by weak compositions. Each count therefore ranges over at most
$$
 1+(k+1)4^k A(3J+2)^k
$$
integers. This proves the same obstruction for $\log J=o(U/k)$ and for any thinning to $n\ge\exp((1/2+\epsilon)U)$ with fixed $\epsilon>0$. Indeed the pair lower bound is $n^2\exp(-o(U))-n$. At $\log J=cU/k$ the original size $N=\exp((3+o(1))U)$ still gives failure for $c<5/6$, by comparing $N^2\exp(-(3c+o(1))U)$ with $N\exp(U/2)$. At the original $J$ even allowing a separate shift list for each input gives only $\exp(o(U))$ triples in total by counting the possible lists.

## 6. Why the same grid cannot be extracted from the actual products

Use the [original recursive parameters](../round15/products.md#2-varying-the-order-during-a-construction) and the [products before the top lift](../round16/logarithm.md#1-stopping-the-initial-construction-just-before-the-lift). There are fixed constants $c_0,C_1>0$ such that every available factor at target $v=(\log U)^4$ has count at least $e^{c_0 v}$, and there are at most $e^{C_1 v}$ choices of its polynomial. Indeed at the bounded base range $u\le U_0$ counts are at least two and the number of distinct order-one representatives is at most $e^{2F(u)}$ by counting pairs. Take $c_0=(\log 2)/U_0$. In the recursion from $v$ to $u$ there are $j\ge u/v$ factors and lifts only increase counts. Also one product of representatives permits at most $4M$ shifts, so the number of choices is at most $e^{2jF(v)}4M\le e^{2F(u)}$ by the budget formula. Induct and use $F(u)\ll u$.

**Small boxes.** Consider any subfamily in which all $k+1$ exact Taylor coefficients belong to respective arithmetic progressions of length at most $A+1$, $A\ge1$, with positive integer steps coprime to every product count in the subfamily. Steps one give ordinary boxes. Then the number of distinct order-$k$ records is at most
$$
 \exp\!\big(O(\log(A+1)+v)\big). \tag{1}
$$
Choose a factorization in a fixed order for each representative. Record the initial factors until their product count exceeds $A$, or until all have been recorded. Include the information whether the record is complete. This costs at most $1+(\log A)/(c_0v)$ factors. In the incomplete case write two products sharing that prefix as $B P,B Q$ with $B(1)>A$. At the first differing Taylor coefficient through degree $k$ the difference is divisible by $B(1)$, by multiplication of integer series. It is also the step times a nonzero integer of absolute value at most $A$, impossible by coprimality. Thus the coding is injective on distinct records. Summing over list lengths proves (1). In particular no thinning of the actual family can yield a box of width $\exp(o(U))$ containing exponentially many different records. The artificial construction permits many more choices per local factor.

**Small changes to actual products.** Suppose two distinct records arise from $B P,B Q$ with a common polynomial factor from their lists. For every fixed $\epsilon>0$, if
$$
 \max(P(1),Q(1))\le J^{1-\epsilon},\qquad J=\lfloor e^{\sqrt U}\rfloor ,
$$
they cannot give a pair in the common-root test, for any offsets in the prescribed intervals. In fact even the last test count differs for *every* common list of $k$ shifts in $[J,3J]$. Write $D'$ for the larger full degree. Let $j$ be the first differing coefficient. Its absolute difference is at least $B(1)$, and every coefficient difference through order $k$ is at most $2B(1)J^{1-\epsilon}(1+D')^k$. The coefficient of the last count coming from $x^j$ is at least $J^{k-j}$ by taking $j$ downward steps to zero then staying there. By the path argument of Section 5 all later terms together cost at most
$$
 2k B(1)J^{1-\epsilon}(1+D')^k 4^k(3J+2)^{k-j-1}
 =o(B(1)J^{k-j})
$$
when $j<k$, since $k\log(2+D')=O(kv)=o(\log J)$. At $j=k$ there are no later terms. Thus the sign of the last count difference is already fixed. This is an exact exclusion for pairs differing in a small subproduct. It gives no upper bound for the contribution of pairs differing across most factors.

The [digit tests](grid.py) use smaller finite parameters and coprime moduli to check the signed corrections, positivity, final lift reversals and CRT prescription. Their [output](grid.txt) does not estimate the number of collisions in actual products.
