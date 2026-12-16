# Large balanced subtrees in prime-offset witnesses

**Rudik Rompich · first and second rounds, proof draft**

This construction separates two questions. Can a witness at prime count contain a full binary tree with a number of large leaves proportional to the logarithm of the prime? Can a residue **require** such branching? We obtain a positive answer to the first question. The [repetition bound](twins.md) explains why this by itself cannot settle the second.

All logarithms are in base two unless indicated otherwise. A large vertex is a spare vertex of hare count greater than 1,024. We use the [original cut series](../../round8/upper.md) in the variable $u$, put $z=(1-u)^{-1}$, and denote its first three coefficients by $h,d,e$. All words use multiplicities at most two and are positive under hare and tortoise. The pairs $(h,d)$ are called units when their gcd is one. Let $N=2he-d(d+h)$.

## 1. A square that restores coprimality

Start with $(2,3,4,5,1,6,7,8,9)$, whose coefficients are $1099,4124,11203$. It is an odd unit, with a single large vertex. At a step join two identical copies on descending disjoint alphabets by a fresh maximum, multiply the series by $z^s$ with $s\ge2$ by full joins to tight leaves, then append a fresh maximum. The two original roots are precisely the two nearest large descendants of the new large root. The intermediate full binary nodes are forced by the alphabet separation. The fresh maximum is a spare. These are the [ordinary operations](../../round8/construction.md) preserving positivity.

Let $t=2d+sh$. The new coefficients satisfy
$$
 h'=ht,\qquad 2d'=t^2+3ht+2N.
$$
Indeed the product has first terms $h^2,2hd,2he+d^2$ and the last lift adds the linear and quadratic coefficients of the padded product to obtain $d'$. In particular $d'\equiv d^2\bmod h$ for odd $h$. For any prime dividing $t$ and outside $2N$, the identity gives $d'\ne0$ modulo that prime. Thus $\gcd(t,2N)=1$ suffices for another odd unit. The product before the lift has a nonunit derivative. Requiring coprimality there would discard the construction. [Lean](Balanced.lean) checks the algebraic implication.

There is a choice $s\le(\log h)^{O(1)}$ at every step. Indeed $N\ne0$ since $N\equiv-d^2\bmod h$. The [coefficient ratio bound](../../round9/transfer.md) and length $<2h$ at a spare root give $|N|\ll h^4$. There are $O(\log h)$ exclusion primes and those dividing $h$ require no restriction. For $l=\log h$ use the [elementary sieve](../../round17/rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) on $[l^{4000},2l^{4000}]$ through $l^4$. Its error is $O(l^{3240})$. Larger primes remove $O(l(l^{3996}+1))$ shifts, negligible compared with $l^{4000}/\log l$. For bounded $h$ existence follows directly by CRT with finitely many possible $d,e$.

## 2. Controlling the growth

Use one such choice at every level. Write $l_j=\log h_j$ and $R_j$ for degree in $z$. Initially the seed is a permutation with a nonnegative cut polynomial, built by full binary joins and ordinary lifts. The polynomial remains nonnegative, so $d_j/h_j\le R_j$. The [lift operation](../../round10/polynomials.md#the-family) gives
$$
 R_{j+1}\le2R_j+s_j+1,\qquad
 l_{j+1}=2l_j+\log(2d_j/h_j+s_j).
$$
First $2l_j\le l_{j+1}\le 3l_j+O(1)$ from $d_j\ll h_j^2$ and the polynomial bound on $s_j$ in $l_j$. Hence $s_j\le\exp(O(j+1))$ and the degree recurrence gives $R_j\le\exp(O(j+1))$. Now the additive term in the second recurrence is $O(j+1)$. Dividing by $2^{j+1}$ and summing proves
$$
 l_j\asymp 2^j,\qquad R_j\le l_j^{O(1)} .
$$
The large tree has exactly $2^j$ leaves and branching depth $j$. The [tests](balanced.py) compare the original word recursion through depth three, then compute truncated series through depth thirteen, with 8,192 leaves and a 115,328-bit count in that last example. Shift three sufficed in the tested examples. No assertion about a universal fixed shift is needed.

## 3. Passing to prime counts

For any sufficiently large $Q$ choose the largest $j$ with $h_j\le Q^{1/4}$. Then $l_j\asymp\log Q$ and the tree has $\gg\log Q$ leaves. The [prime estimate used for transfer](../transfer.md#2-distribution-of-the-auxiliary) gives $\gg Q/(h_j\log Q)$ primes $q\in(Q,2Q]$ with $q\equiv d_j\bmod h_j$. The shift $(q-d_j)/h_j$ is at least two by the degree bound. An ordinary lift after that shift gives count $q$ and binary sum $D_q$ with
$$
 2h_j D_q=q^2+3h_j q+N_j .
$$
Only $O(1)$ candidate primes divide $N_j\ne0$ because $|N_j|\ll h_j^4$. Every other prime gives a unit, preserving the large subtree. The new degree is $O(Q)$.

## 4. Keeping the lower exponent with a deep subtree

For example take the [two-generation input](schedule.md) with $b,\deg P\le2^{2.825L}$ and total reciprocal mass at least $2^{0.298L}$ of distinct normalized order-two records. Set $a=10^{-5}$, $Q=2^{aL}$. Each $b$ is divisible by at most $2.825/a$ primes from the preceding supply. Averaging in reciprocal mass gives **one** $q$ missing from counts carrying at least half the mass. Fix its word and join it to each of those inputs. The product remains a unit by coprimality. Distinct normalized records remain distinct, since the same nonzero-constant series cancels in the truncated rational power series ring, including after any aligning shift. The log mass is at least $(0.298-a)L-O(1)$.

Thus we may use the [prime comparison](inputs.md) with count and degree budget $2.82502L$, log mass $0.29798L$ after thinning and $y=2^{5.95L}$. Indeed $2(2.82502)+0.29798=5.94802<5.95$ and $0.05008\cdot 5.95=0.297976<0.29798$. Every resulting witness has a complete binary subtree with $\gg\log p$ large leaves, since its marker has $\gg\log Q$ leaves. In particular for every fixed $r$ the original $b_r$ is $\gg_r\log p$ in these witnesses. This gives the same proposed dyadic exponent $0.05008$ with that additional geometric requirement.

This last statement inherits the full lower-bound assumptions. It does not show the subtree is essential to a residue. Its two children at each split have identical codes, so the entire binary part disappears under [deletion of repeated siblings](twins.md). This identifies a limitation of raw branch counts as a guide to the remaining problem.
