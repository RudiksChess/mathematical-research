# Two prime factors beyond the prefix cutoff

**Rudik Rompich · conditional reduction and finite tests**

The goal here is a lower bound on [prime offsets](../transfer.md) with a witness whose prefix count exceeds $p^{3/5}$ and whose tree retains many distinct branches. I give a reduction to **two statistics of disjoint pairs**. Both can be computed without testing the final integers for primality. The required asymptotic bounds for disjoint pairs remain open. For pairs sharing a factor the estimates below already suffice.

## 1. Input and construction

Write $h,d,e$ for the first three weak hare cut coefficients of a word, and $N_h=2he-d(d+h)$. Subscripts on word data include the choice of word. Use the [proposed marker construction](../audit/distinct.md#2-keeping-many-distinct-prime-offsets) as an explicit input hypothesis. At each large scale $H$ it supplies at least $H^{1.05063}$ labels $(h,d\bmod h)$ with $H<h\le2H$ prime and $h\nmid d$. Choose one word for each label. The words end with a fresh maximum above a nonempty positive prefix, have positive hare and tortoise counts and multiplicities at most two, and carry the balanced coprime-sibling subtrees of that construction. Only the last geometric conclusion uses those subtrees.

Take
$$
 H=X^{0.302},\qquad Q=X^{0.303},\qquad \alpha=0.05062,\qquad
 \gamma=0.605\alpha=0.0306251.
$$
Thin the two pools arbitrarily to $L=\lceil H^{1+\alpha}\rceil$ and $K=\lceil Q^{1+\alpha}\rceil$ labels respectively. The prime ranges are eventually disjoint. Join one word from each pool on descending disjoint alphabets with a fresh maximum. Index the $LK$ choices by $i$. The product data are
$$
 b_i=hq,\quad D_i=q d_h+h d_q,\quad E_i=q e_h+h e_q+d_hd_q,\quad
 N_i=2b_i E_i-D_i(D_i+b_i)=q^2N_h+h^2N_q .
$$
Thus $D_i$ and $N_i$ are units modulo $b_i$. The pair $(b_i,D_i\bmod b_i)$ identifies $i$ by factorization and reduction at $h,q$.

A hit at $n\in(X,2X]$ means $n\equiv D_i\bmod b_i$. The [length](../../round8/upper.md) and [coefficient](../../round9/transfer.md) estimates give $d_h=O(h^2)$ and $e_h=O(h^3)$, likewise for $q$. Hence $D_i/b_i=O(Q)$, all determinants below are polynomially bounded, and $s=(n-D_i)/b_i\asymp X^{0.395}$ is eventually at least two. Multiply the cut series by $z^s$, $z=(1-u)^{-1}$, using a [tight full join](../../round8/construction.md), then lift by a fresh maximum. This preserves positivity and gives hare count $n$ with prefix count $b_i>n^{3/5}$. Its two large nearest spare children have distinct prime counts and their marked subtrees survive the repeated-sibling deletion. In particular each such witness retains $\gg_r\log n$ branches after any fixed $r$ terminal layers are removed. The new binary sum modulo $n$ is
$$
 a_i(n)\equiv E_i+sD_i+\tbinom{s+1}2 b_i\pmod n,\qquad
 2 b_i a_i(n)\equiv N_i\pmod n .
$$
For prime $n$ this gives the desired offset unless $n\mid N_i$. There are $O(1)$ such primes per label since $N_i\ne0$.

## 2. Disjoint pairs and an explicit target

Let $F(n)$ count hits, $T=\lfloor2X\rfloor-\lfloor X\rfloor$ and $M=\sum_i 1/b_i\asymp X^\gamma$. For each **ordered** pair with $(b_i,b_j)=1$, solve the two hit congruences. Their period $b_i b_j>X$ allows at most one solution in the interval. Write $A_{ij}=1$ if there is one and zero otherwise. Form
$$
 R=\sum_{(b_i,b_j)=1}\left(A_{ij}-\frac{T}{b_i b_j}\right),
 \qquad \Delta_{ij}=b_jN_i-b_iN_j.
$$
Let $C$ count such pairs with $A_{ij}=1$ whose solution $n$ satisfies $n\mid\Delta_{ij}$ and $(n,2N_iN_j)=1$. Optionally require that $n$ have no prime factor $\le X^{0.0004}$, which still includes every prime in the interval.

**Sufficient test.** Suppose for some $0<\eta\le\gamma$ the chosen pools satisfy
$$
 \max(R,0)=o(XM^2/\log X),\qquad C\ll X^{1+2\gamma-\eta}. \tag{1}
$$
Then the reciprocal mass of distinct prime offsets admitting the above witnesses on $(X,2X]$ is $\gg X^\eta/\log^2 X$. The first test means that the positive part of $R$ is $o(XM^2/\log X)$. In terms of the $X^{1.21+2\gamma}$ scale of the number of pairs, it asks for cancellation in the centered count, while the second asks for a saving of $X^{0.21+\eta}$ in the uncentered count.

### Prime placement

With expectation over integers in the interval,
$$
 \frac{\mathbb E(F-M)^2}{M^2}=\frac R{TM^2}+O(X^{-0.015}). \tag{2}
$$
Indeed $\mathbb EF=M+O(LK/T)$. For the second moment the diagonal costs $\mathbb EF$, and distinct labels with the same modulus are incompatible. When just $h$ is shared, fixing the first label and the second $q'$-word forces at most one second $h$-word by $q d_h\equiv q'd'_h\bmod h$. Each compatible pair has period $hqq'\ll X^{0.908}$, so these pairs contribute at most
$$
 O(LK^2/(HQ^2))=O(M^2 H/L).
$$
Sharing $q$ costs $O(M^2 Q/K)$ by interchanging the roles. In the sum of independent densities $1/(b_i b_j)$, *all* overlapping pairs together also cost $O(M^2(H/L+Q/K))$, since each prime $h$ has at most $2H$ labels and each $q$ at most $2Q$. The disjoint part is accounted for exactly by $R$. This proves (2), using $0.302\alpha>0.015$.

By Cauchy–Schwarz and the prime number theorem, (2) and the first test give
$$
 \sum_{X<p\le2X} F(p)=(1+o(1))M(\pi(2X)-\pi(X)).
$$
The $O(LK)$ zero-offset hits are negligible.

### Equal offsets

For two different labels hitting the same $n$, one has $\Delta_{ij}\ne0$. Indeed $N_i/b_i$ is reduced, so equality of the fractions would force equal moduli, impossible at a common hit. Equal offsets force $n\mid\Delta_{ij}$. Thus each fixed pair costs at most $O(1)$ primes, or $X^{o(1)}$ integers by the divisor bound. For the latter, for any fixed $\epsilon>0$ each prime power $\ell^v$ contributes $v+1\le\ell^{\epsilon v}$ when $\ell\ge2^{1/\epsilon}$ and costs only a bounded extra factor for each of the finitely many smaller primes.

For overlapping pairs we already bounded the number of compatible choices. All their off-diagonal equalities together cost at most
$$
 (LK^2+L^2K)X^{o(1)}=O(X^{0.96}),
$$
since $0.908(1+\alpha)<0.96$. Thus even deleting every hit involved in such an equality is inexpensive. Every remaining off-diagonal prime collision of nonzero offsets is charged to $C$. If $J$ is the number of nonzero prime hits, Cauchy–Schwarz on multiplicities gives at least
$$
 \frac{J^2}{J+O(X^{0.96})+C}
$$
distinct pairs $(p,a)$. Weighting by $1/p\ge 1/(2X)$ proves the claim.

## 3. Two intermediate conclusions

**Rough integers.** Without either test, under the input hypothesis there are $\gg XM/\log X$ hits with $(n,2N_i)=1$ and every prime factor of $n$ exceeding $Z=X^{0.0004}$. Indeed for each label the shift interval has length $X/b_i$. Each prime through $Z$ forbids one residue, so the [elementary sieve](../../round17/rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) applies with error $2Z^{810}=2X^{0.324}$. Excluding the $O(1)$ larger prime divisors of $2N_i$ costs $O(X/(b_i Z)+1)$ further shifts since $(b_i,N_i)=1$ and $b_i$ is odd. Each surviving $n$ has at most 2500 prime factors with multiplicity for large $X$. The overlapping collision deletion still costs $O(X^{0.96})$. Under the **second test alone** one therefore gets $\gg X^\eta/\log^2 X$ distinct reciprocal mass on these rough integers. This does not establish prime placement.

**Excluding tiny alternative prefixes.** Assume also the [catalogue estimate at $8/3$](../audit/sharp.md). Then under (1) the same lower bound holds even after deleting every prime offset having *any* witness with prefix count $\le p^{0.147}$. To see this, the [prefix encoding](../audit/capacity.md) specifies a multiset of $d$ nearest spare codes, product count $b_0$, a power $C(u)^j$ with $0\le j\le d$, and a shift by $z^t$. The invariant $N_0=2b_0 E_0-D_0(D_0+b_0)$ is unchanged by this shift, as direct expansion shows. Consequently the number of candidate keys $(b_0,N_0)$ up to $b_0\le B$ is at most
$$
 B^{8/3}\sum_{\text{multisets}}(1+d)\prod_{\nu=1}^d h_\nu^{-8/3}\ll B^{8/3}.
$$
Restrict to keys realized at some prime in our interval, so their coefficients before removing the shift are polynomially bounded by the same length and cut estimates. Equality of offsets forces $p\mid b_0N_i-b_iN_0$, a nonzero integer since $N_i/b_i$ is reduced and $b_0<b_i$. There are only $O(1)$ such primes per key and label. Taking $B=(2X)^{0.147}$ deletes
$$
 O(LK B^{8/3})=O(X^{0.997+\gamma})=o(XM/\log X)
$$
hits before Cauchy–Schwarz. This leaves open whether all representatives must exceed $p^{3/5}$ or must branch.

**Corollary with the tilted weights.** Under the [new catalogue estimate](upper.md#4-from-the-weighted-inventory-to-prime-offsets) the exclusion extends to $b_0\le p^{0.175}$ and even to $b_0\le p^{79/450}$. Use the weights $w_\nu=\lambda^{-\alpha_\nu}h_\nu^{-\sigma}$ of that note. Here $\alpha_\nu$ is a code parameter unrelated to our thinning exponent. Restrict first to multisets arising from an eligible prefix. Positivity for tortoise implies $\sum_\nu\alpha_\nu\ge j\ge0$. Since $\lambda=18/25<1$, each such multiset with $b_0\le B$ contributes at most
$$
 (1+d)B^\sigma\prod_\nu w_\nu
$$
keys. Now enlarge the **weighted** sum to all multisets. Its convergence gives $O(B^\sigma)$ keys without asserting unweighted convergence. For $\sigma=9/4$ the power cost is $0.605+0.175\sigma=0.99875<1$. With the strict improvement $\sigma<9/4$, one has $0.605+(79/450)\sigma<1$ as well. Thus the same deletion argument works. Conversely the stronger upper bound indicates that the present moduli $b_i\asymp X^{0.605}$ are still too small to supply reciprocal mass of exponent one.

[Finite checks](arithmetic.py) and [output](arithmetic.txt) exercise the moment and determinant accounting on small genuine word labels. They do not test (1) asymptotically.
