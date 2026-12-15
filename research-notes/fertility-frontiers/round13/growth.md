# How many spare levels are necessary for large prime rows?

These are proposed proofs for review. They give a sharp hierarchy at each fixed spare depth and locate the depth needed to reach the [round 12 typical scale](../round12/typical.md) up to a lower-order error. They do not prove a positive constant on the unrestricted $R$ scale.

## 1. Definitions and results

Use the canonical tree of a hare-positive word of multiplicities at most two. At a nonconstant node ending in $a$ copies of the maximum, let $r$ be the number of maximal positive blocks left after those copies are deleted. A node is spare when $r<a+1$. Its type $(a,r)$ is then $(1,1),(2,1)$ or $(2,2)$. The **spare depth** counts the maximum number of spare nodes on a single root-to-leaf path. In particular the number of full levels is unrestricted.

For prime $p$, let $\mathcal B_{p,d}$ be the set of different positive tortoise values of words $W$ with $H(W)>0$, $D_H(W)=p$ and spare depth at most $d$. Each belongs to the double-occurrence row by [completion](../round8/construction.md). Allow also the larger set $\mathcal R_{p,d}$ of all $T(W)>0$ with
$$
 0<H(W)<p,\qquad D_H(W)\in\{p,p+H(W)\},\qquad
 \text{spare depth of }W\le d .
$$
All these words are nonempty and have multiplicities at most two. We have $\mathcal B_{p,d}\subseteq\mathcal R_{p,d}$ since $D_H\ge2H$. We need no converse. The [prime reduction](../round8/upper.md#statement) puts each full-row value greater than one in this larger family for some depth. The depth here is that of the reduced word, before double-occurrence completion.

Write $t=\log X$, $l=\log t$, $R(X)=t^2/l$, $K=2^{\log^* X}$. Write $L_0(x)=x$, $L_{i+1}(x)=\log L_i(x)$, taking $X$ sufficiently large whenever iterating. Put
$$
 F_d(v)=v L_{d-2}(v)L_{d-1}(v)\qquad (d\ge2).
$$

**Fixed-depth theorem.** For each fixed integer $d\ge2$ and real $B>0$, outside $O_{d,B}(X/t^B)$ primes $p\in(X,2X]$,
$$
 \log |\mathcal B_{p,d}|\ \asymp_{d,B}\
 \log\max\mathcal R_{p,d}\ \asymp_{d,B}\
 \frac{t^2}{F_d(l)}. \tag{1}
$$
Both cardinality and maximum in either set have this log order. The lower bound gives this many values on the log scale each at least as large on the same scale. At depth one the corresponding log order is $t$ for every sufficiently large prime.

For instance the orders at depths two and three are $t^2/(l^2\log l)$ and $t^2/(l\log l\log\log l)$. Each fixed increase in depth improves the order, and every fixed depth falls short of $R(X)$ by more than $K$.

**Growing-depth theorem.** Set $n=\log^* X$ and $d_*=n-\log^* n-10$. For every fixed $c>0$, at most
$$
 X\exp(-\Omega_c(t/K))
$$
primes in the interval have any witness in $\mathcal R_{p,d_*}$ with $\log T\ge cR(p)/K$. In contrast, outside $O_B(X/t^B)$ primes, the construction in [typical.md](../round12/typical.md) attains $c_B R(p)/K$ in log height and log cardinality at depth at most $n+O(1)$ for a fixed $c_B>0$. Thus the minimum depth for attaining this latter log height is $(1+o(1))\log^* X$ on a density-one set of primes.

For fixed $0<c<1/4$, put $\rho(c)=(1-\sqrt{1-4c})/2$. The number of primes with any such depth-at-most-$d_*$ witness of $\log T\ge c R(p)$ is at most
$$
 X^{1-\rho(c)+o(1/K)}. \tag{2}
$$
Consequently, in the range of the [improved frequency lower bound](../round12/frequency.md), the overwhelming majority of primes reaching the given threshold require more than $d_*$ spare levels to do so. This extends the separation from the original single-level formula to **all** trees of those depths.

## 2. Counting compressed subtrees

Use [the local formulas](../round8/upper.md#1-local-computations) and the [compression of full nodes](../round9/seeds.md#compressing-full-vertices). With $z=(1-u)^{-1}$, $J=1+u^2z$ and $F=G^H/z$, the product of child series $F$ immediately below a spare vertex is
$$
 z^w J^j\prod_i F_i,
$$
where the $F_i$ are for the nearest spare descendants. The integers $w,j$ are nonnegative, and $j$ counts suppressed full nodes of type $(2,3)$ in this region. The spare type, $w,j$, and the **multiset** of child codes determine the whole series. Order is immaterial by the local formulas. If $b$ is the count at the vertex and $b_i$ those of its compressed children, then
$$
 b\ge\max(2,1+w)\prod_i b_i . \tag{3}
$$
Indeed $b$ is the first or second coefficient after the constant in $z^{1+w}J^j\prod F_i$, and the second is at least the first. For $w=0$ with children, $[u]F_i\ge b_i$ follows by the two endpoint cuts counted in $D_H$. With no children the bound $b\ge2$ follows directly from being spare. In particular $b\ge2^s$ for a code with $s$ spare vertices.

Let $j_{\rm tot}$ sum the $j$ entries in the code, and use weights
$$
 \nu_\theta=\frac{(3/2)^{s-j_{\rm tot}}}{b^{1+\theta}},\qquad 0<\theta\le1/2 .
$$
For a code of any actual subtree this is at most $(3/4)^s\le3/4$. For a forest of first spares in a tortoise-positive word the **product** of the factors $(3/2)^{s-j_{\rm tot}}$ is at least one. Indeed the balance (ascents minus descents) is nonnegative by tortoise positivity. It increases by at most one at a spare and decreases by one at full type $(2,3)$, the only negative increment. Any extra decreases above the first spares only strengthen the claim.

Write $Z_d(\theta)$ for the sum of the weights over realizable spare-root codes of depth at most $d$. No tortoise positivity is required for individual codes. At depth one, with no compressed children, the count for each fixed type and $j$ is either $1+w$ or $\binom{w+2}{2}+j$. Hence at each count $b\ge2$ the total weight is $O(b^{-1-\theta})$ by summing the geometric factor in $j$. In particular $Z_1\ll1/\theta$. By (3), the total factor available from the data at a new root is at most
$$
 C_1\sum_{w\ge0}(1+w)^{-1-\theta}\sum_{j\ge0}(3/2)^{-j}
 \le C_2/\theta
$$
after taking out the product of child weights. Thus the multiset generating function gives
$$
 Z_{i+1}\le (C_2/\theta)\prod_{\text{depth}\le i}(1-\nu_\theta)^{-1}
 \le (C_2/\theta)\exp(4 Z_i). \tag{4}
$$
All constants here are absolute. In particular every fixed-depth sum converges for every $\theta>0$ in this range. For $\exp_0(x)=x$, $\exp_{j+1}(x)=\exp(\exp_j(x))$, (4) implies
$$
 Z_d(\theta)\le \exp_{d-1}(C_3/\theta) \tag{5}
$$
with an absolute $C_3$. For instance take $Y_i=8Z_i+2\log(8C_2/\theta)+10$ with $C_2\ge1$. Then $Y_{i+1}\le\exp(Y_i)$ by (4).

### Sharpening the bottom level at fixed depth

The [valuation inequality](../round8/upper.md#1-local-computations) gives $v_q(G_W)\le1$ at the reduced root because $(H,D_H)=1$. At a full node orders add. At a spare they can drop by at most two. Hence in a word of depth at most $d$, among the compressed children of **any** spare node at most $M=1+2d$ have counts divisible by a given prime $q$. Indeed the parent's order is at most one plus twice its number of strict spare ancestors and the sum of the child orders is at most its order plus two. A count divisible by $q$ has order at least one.

Restrict $Z_i$ to codes respecting this sibling condition throughout, calling the sum $Z_i^{(M)}$. For fixed $M$,
$$
 \log Z_2^{(M)}(\theta)\ll_M \frac1{\theta\log(1/\theta)}
 \quad(\theta\to0). \tag{6}
$$
To see this, take $r$ children of depth one. Each code can occur at most $M$ times, so we may use ordered lists and multiply by $(M!)^r/r!$. At each count the total code weight is at most $C_4 b^{-1-\theta}$. For ordered counts, distributing each prime power among at most $M$ of the entries gives the upper bound
$$
 \prod_q\sum_{j=0}^{\min(M,r)}
 \binom rj(q^{1+\theta}-1)^{-j} . \tag{7}
$$
For $q\le r$ the factor is $\le(1+r/(q-1))^M$ by $\binom rj\le r^j$. The product there is $\le4^{Mr}$ by including all integers from two to $r$. For $q>r$ the factor is at most $(1-q^{-1-\theta})^{-r}$. Now
$$
 \prod_{q>r}(1-q^{-1-\theta})^{-1}
 \le\frac{\zeta(1+\theta)}{\sum_{j\le r} j^{-1-\theta}}
 \ll\frac1{\theta\log(1/\theta)}\qquad(r\ge\theta^{-1/2}).
$$
The last inequality follows by restricting the denominator to $j\le\theta^{-1/2}$. Summing over these $r$ with the factorial gives the exponential of $O_M(1/(\theta\log(1/\theta)))$. For smaller $r$ the bound $O_M(1/\theta)^r$ costs only $\exp(O_M(\theta^{-1/2}\log(1/\theta)))$, including the sum. The prefactor at the spare root is $O(1/\theta)$ by (3). This proves (6). Iterating (4), for each fixed $d\ge2$,
$$
 \log Z_d^{(1+2d)}(\theta)
 \le\exp_{d-2}\left(\frac{C_d}{\theta\log(1/\theta)}\right) \tag{8}
$$
for a constant depending only on $d$.

## 3. The exceptional-set estimate

We give details because the bounded-depth restriction is on the whole tree, and the first spares can themselves be arbitrarily large. Use [the stopping argument](../round8/upper.md#3-a-bound-on-the-number-of-expensive-lifts) with $N=2X$, $S=\lceil l^4\rceil$, cutoff $L=2(S+1)(2N)^{1/(S+1)}$. Stop at the first unit or first spare of length at most $L$ on each branch. Write $m$ for the number of these stopped spares, $P$ for the product of their counts, $b_*$ for the number of spare nodes above the stops. All those ancestors have length greater than $L$, and the antichain argument gives $b_*=O(S^2)$. Thus any prime divides at most $K_0=1+2b_*=O(l^8)$ stopped counts. Choosing one prime per count yields
$$
 \log P\ge m\log(m/K_0)-O(m) \tag{9}
$$
for $m\ge1$, by the factorial bound or by sorting the primes with repetition at most $K_0$. In particular $m=O(t/l)$.

By the interval lemma the number of tortoise lifts of length above $L$ is at most $m+b_*$. Each lift costs at most the log of its length in log fertility. All shorter lifts together cost $O(t^2/l^4)$ since the balance is at most $\log_2(2X)$. The length estimate in [the same proof](../round8/upper.md#4-a-length-estimate-and-the-constant) gives
$$
 \log |W|\le t-\log P+O(t/l^4+\log t).
$$
Indeed the lengths of the stopped units total $O((1+b_*)X/P)$, stopped spares cost at most $mL$, and the remaining unary and branching vertices are bounded by the same terms up to constants. In particular, writing $u=ml/t$,
$$
 \log T(W)\le (u(1-u)+O(\log l/l))R(X). \tag{10}
$$
For $m\ge t/l^4$ this uses $\log(m/K_0)\ge l-O(\log l)$. Smaller $m$ give the bound directly. For thresholds shrinking with $X$ we will also use $\log T(W)\le O(mt+t^2/l^4)$.

**Counting forests.** The product $A$ of the first-spare counts is $H(W)$, with the empty product equal to one. From the multiset of their full codes the residue of $D_H(W)$ modulo $A$ is determined because at the suppressed full nodes the ratio $D_H/H$ adds up to an integer correction. Hence such a forest specifies just one class of $p\bmod A$ and at most $3X/A$ integers in our interval. We may ignore the full nodes above the first spares entirely.

Separate the $b_*$ large ancestors from the $m$ stopped spare-root subtrees. To encode the upper forest, order the large ancestors as a plane forest (at most $4^{b_*}$ shapes), with the spare type and $w,j$ at each vertex. Attach each stopped subtree to its nearest large spare ancestor, or to the virtual top. Within each of these $b_*+1$ locations they form a multiset. Their order relative to each other or to large children does not affect the series, which is symmetric in the child series. By (3) and the balance weight, $1/A$ is bounded by $(2X)^\theta$ times the product of stopped weights and the upper-node factors used for (4). Each counted stopped code occurs at most $K_0$ times, as its count has a prime divisor. The multiplicity of each pair (location, code) thus also satisfies this bound. Passing to ordered lists of such pairs costs at most $K_0^m/m!$, since $j!\le K_0^j$ for $j\le K_0$.

Consequently the number of possible primes at given $m,b_*$ is at most
$$
 3X(2X)^\theta (C_5/\theta)^{b_*}
 \frac{((b_*+1)K_0 Z)^m}{m!}. \tag{11}
$$
Use $Z=Z_d^{(1+2d)}$ for fixed depth, or $Z=Z_d$ without any sibling restriction. This estimate allows multiple representations of the same class and counts all stopped trees without any length constraint.

**Fixed depth.** Put $g=L_{d-2}(l)L_{d-1}(l)$ and take $\theta=A_d/g$ with a sufficiently large fixed $A_d$. By (8), $\log Z\le l/4$ for large $X$, since $\theta\log(1/\theta)\sim A_d/L_{d-2}(l)$. If $m\ge C'_d t/(lg)$ with sufficiently large $C'_d$, then $\log m=l-O_d(\log l)$ and the log of (11) is at most $t+\theta t-ml/2+O_d(l^8\log l)\le t-\Omega_d(t/g)$. Summing over $m,b_*$ costs only a polynomial in $t$. Smaller $m$ have $\log T(W)\ll_d t^2/(lg)$ since $lg\le l^2\log l$. This proves the upper claim for height, and for cardinality by $|\mathcal R_{p,d}|\le\max\mathcal R_{p,d}$ whenever nonempty.

**Growing depth.** Take $\theta=K^{-2}$. From (5), $\log Z_{d_*}(\theta)\le\sqrt l$ for sufficiently large $X$. Indeed $L_{d_*-2}(\sqrt l)\ge L_{d_*}(l)$ for large $l$, and the latter has $\log^*$ equal to $n-2-d_*=\log^* n+8$. This exceeds $\log^*(C_3 4^n)$ by at least one, since the latter is at most $\log^* n+3$ for large $n$. Thus $L_{d_*-2}(\sqrt l)>C_3 K^2$. When $m\gg_c t/(lK)$ formula (11) now costs at most $X\exp(-\Omega_c(t/K))$ after summation. This proves the growing-depth obstruction by the crude height bound above. For a fixed threshold $cR(p)$, (10) implies $m\ge(\rho(c)-O_c(\log l/l))t/l$. Since $K=l^{o(1)}$, (11) then gives (2).

## 4. Matching lower bounds

We now construct labels at each fixed depth $d\ge2$. With $C$ a sufficiently large absolute constant and $U$ sufficiently large in terms of $d$, we claim there are distinct records $(a,D\bmod a)$ satisfying
$$
 \log a\le C_d' F_d(U),\quad
 \omega(a)\le C,\quad
 W=\sum_{\rm records}1/a\ge e^U,\quad
 \max_{q\ \mathrm{prime}}\Pr(q\mid a)\le e^{-U}. \tag{12}
$$
Here sampling is proportional to $1/a$. Each record has $a=H$, $(a,D)=1$, and is realized by a word of spare depth at most $d$, ending with a fresh maximum after a nonempty positive prefix for both rules. The whole word has $T>0$, and its hare polynomial is nonmonomial with nonnegative coefficients and degree at most $a+1$. The two cut series need not coincide.

**One promotion step.** Suppose initially we have distinct records realized by products on descending disjoint alphabets, after joining by fresh maxima. Their counts $b$ are at most $e^L$ where $L\ge10CU$, their residues are units, the reciprocal mass is at least $e^{3U}$, and their hare polynomials have degree at most $2b$ and positive variance. Assume tortoise positivity. Thin to reciprocal mass $S\in[e^{2U},2e^{2U}]$. Use the [sieved lift argument](../round12/typical.md#3-lifting-with-controlled-collisions) with $A=2L+3U$ and width $L/2$. More explicitly choose
$$
 e^A<a\le e^{A+L/2},\quad a\equiv D\bmod b,\quad
 \text{all prime divisors above }e^{4L/C},\quad
 (a,2bE-D(D+b))=1.
$$
The [uniform sieve](https://websites.umich.edu/lagarias/675notes/Estimate5-2015.pdf) over the $\gg L$ dyadic intervals supplies reciprocal mass $\gg_C1/b$ per input. For each pair, duplicate outputs must divide the same nonzero determinant as in the cited proof, so there are $O_C(1)$ per pair by roughness. The weight removed is $O_C(e^{2L}S^2e^{-A})=o(S)$. The bound (5) there gives prime inclusion probability $O_C(L(e^{-4L/C}+e^{L-A}))\le e^{-U}$. Each count has at most $C$ prime factors and log count less than $4L$.

Use tight padding of size $(a-D)/b\ge2$ and one ordinary lift. The new truncated word is tortoise-positive because the separated join preserves positivity, and the fresh maximum preserves it again. The new hare polynomial has degree at most $a+1$ and is nonmonomial by the ordinary lift formula. Its new residue is a unit by the determinant identity. Tight words have no spare vertices, and separated joins introduce only full nodes. The final ordinary lift adds exactly one spare level. This proves the promotion claim using only hare series in the arithmetic.

**Base $d=2$.** Instead of the quadratic seeds of depth two, start with the [doubled factors](../round11/bonus.md#1-a-second-set-of-factors)
$$
 J_a=z^2(1+z+\cdots+z^{a-2}+z^a).
$$
They have depth one, with a doubled maximum above two tight blocks, positive tortoise count, hare count $a$ and binary sum $a(a+3)/2+1$. In particular the residue is one for odd $a$. For $L_0=C_6 U\log U$ use labels
$$
 a=P v,\qquad e^{2L_0}<P\le e^{3L_0}\text{ prime},\qquad
 1\le v\le e^{L_0},\qquad q\mid v\Longrightarrow q>U^{10}\quad(q\text{ prime}).
$$
As in [the original formula's lower bound](../round12/frequency.md#lower-bound), their reciprocal mass is $\gg L_0/\log U$, and under reciprocal sampling each prime $q$ divides the count with probability $O(1/q)$ for $q>U^{10}$ and zero otherwise. Indeed the reciprocal mass of the markers is bounded below by a constant, and that of the rough parts is bounded below by the harmonic sum through $e^{L_0}$ divided by the Euler product through $U^{10}$. Take $C_6$ sufficiently large that the mass exceeds $e^5 U$.

Take $j=\lceil U\rceil$ independent draws. The probability of a shared prime is $O(j^2L_0 U^{-10})=o(1)$. After discarding failures and forgetting order, the product count $b$ and residue $D\bmod b$ recover the entire collection. Its prime factors above $e^{2L_0}$ are exactly the markers, and for each such $P$,
$$
 D\equiv b/(Pv)\pmod P,\qquad v\equiv (b/P)D^{-1}\pmod P .
$$
Since $v<P$ this is unique. Thus we have distinct unit records of total weight $\ge(e^5 U)^j/(2j!)\ge e^{3U}$. Their degrees are at most $\sum (a+2)\le2b$ for large $U$, and all have positive variance. With $L=4j L_0=O(U^2\log U)$ a promotion gives (12) at depth two.

**Induction for fixed $d\ge3$.** Use the labels of depth $d-1$ at $V=C_7\log U$ and take $j=\lceil 6U/V\rceil$ draws. Here $C_7$ is a sufficiently large absolute constant depending on $C$. The probability of a shared prime is $O_C(j^2e^{-V})=o(1)$. A product count and residue admit at most $j^{Cj}$ unordered collections by [partitioning the prime powers](../round12/typical.md#2-counting-products-before-the-lift). After keeping one per record the weight is at least
$$
 \frac{e^{jV}}{2j!\,j^{Cj}}\ge e^{3U}.
$$
The degrees are at most $2b$ as before. A promotion with $L=\max(10CU,j C'_{d-1} F_{d-1}(V))$ gives (12), since
$$
 j F_{d-1}(C_7\log U)\ll_d U L_{d-2}(U)L_{d-1}(U)=F_d(U).
$$

**Prime rows.** Put $U=(B+2C+30)l$ and $r=\lfloor t/(100 C_d' F_d(U))\rfloor$. Apply the [outer second moment](../round12/typical.md#4-the-outer-second-moment-with-multiplicities) to the labels (12), with its one additional prime of size $X^{1/10}$ using the ordinary quadratic seed of depth two. All hypotheses concern the hare count, binary residue, number of prime factors and sampling probabilities, exactly as in (12). Thus with at most $O_B(X/t^B)$ failures among integers $p\in(X,2X]$, we have a coprime collection and an admissible congruence. The interval version follows by the same CRT rounding bound. Its product $A\le2X^{11/100}$ and initial binary ratio is at most $\sum(a_i+1)$ over the input counts.

To justify the tortoise construction when the two series differ, use the [general shared-wrap argument](../round10/analytic.md#from-the-tests-to-a-prime-row). For each nonauxiliary factor, both $T_i$ and its truncated count $b_i$ are positive and $X^{o(1)}$. Indeed its length is below $2a_i$ by the spare-root bound, and the same count and length upper bounds apply to its positive prefix. Thus both tortoise counts are bounded by $(2a_i)^{\log_2 a_i}$ by the balance and lift bounds, while $\log a_i=O_{d,B}(l^2\log l)$. For the auxiliary prime the respective counts are at most $2X^{1/10}$ and two.

Choose $r+1$ primes in $[X^{1/2},2X^{1/2}]$ as an unordered multiset and assign them in sorted order. For each choose the least nonnegative $k_i$ making $T_i+2b_i k_i$ divisible by the assigned prime. This takes $k_i<2X^{1/2}$ and the complementary factors are below $X^{1/2}$, so unique factorization recovers the multiset. The binary ratio increases by $2\sum k_i$, leaving an integer tight exponent at least two by $p/A\gg X^{79/100}$. The [prime number theorem](https://mathweb.ucsd.edu/~jverstra/261b-part7.pdf#page=4) and the factorial bound give $\exp(\Omega(rt))$ distinct values each of size at least $\exp((r+1)t/2)$. Shared wraps introduce no spare levels. In the wrap $Yv\mapsto vYvm$ the two maximal hare blocks before $m$ are $v$ and $Yv$. Their join is a full node. This proves the lower bound of (1).

The same depth accounting applies to [the variable-depth recursion](../round12/typical.md#1-the-invariant-and-the-cost-recurrence). Its base has depth two and every recursive increase contributes one. There are at most $\log^* U+O(1)$ such increases. The auxiliary seed, wraps and tight joins add no further depth beyond the maximum of two and that of the seeds. This proves the growing-depth upper estimate on the minimum required depth.

### Frequency at bounded depth

For each fixed $d\ge2$ and $0<c<35/144$, the number of primes in the dyadic interval with $\log\max\mathcal R_{p,d}\ge cR(p)$ is
$$
 X^{1-\rho(c)+o(1)}.
$$
The same holds for the log cardinality and for $\mathcal B_{p,d}$. The upper bound is (2). For the lower bound, the original [quadratic seeds](../round8/construction.md) start from $12$ with one spare level, use full joins for the padding, then gain one spare level in a fresh lift. All outer joins and shared wraps are full. Thus the entire [single-level lower bound](../round9/analytic.md#matching-the-exponents) already lies in $\mathcal B_{p,2}$. For the stated classical range use the two [classical estimates (1.4) and (1.5)](https://arxiv.org/pdf/2507.08296v2#page=2) in place of the preprint estimate in that argument, replacing $30/13$ by $12/5$ and $13/30$ by $5/12$. With [Chen–Gupta–Li v2, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3) the same conclusion holds for $0<c<221/900$. Neither endpoint is asserted.

The improved lower bound of [round 12](../round12/frequency.md) also has a depth interpretation. The local labels there come from the variable-depth recursion above followed by two ordinary lifts with tight padding. Their input scale is bounded by $X$, hence their spare depth is at most $n+O(1)$. The final assembly adds no spare level. Thus in the indicated ranges the secondary gain over (2) is attainable within $n+O(1)$ spare levels.

## 5. Depth one

All first spares have no spare descendants. For a first spare $V$ the balance $\delta(V)$ is at most one. If it is positive, its type must have one child and there can be no suppressed full type $(2,3)$ below it. More generally the [interval lemma](../round8/upper.md#2-comparing-the-two-trees) guarantees at least $\delta(V)-1$ complete tortoise lifts in $V$. When there are fewer than $\delta(V)$, this is a loss, and $V=Yv$ has a unique fresh maximum above a positive hare and tortoise prefix. The prefix has no spare vertices and nonnegative balance. Its polynomial is therefore $z^h$ for some $h\ge2$. Thus $H(V)=h$, $D_H(V)=h(h+3)/2$. Full ancestors imply $H(V)$ divides $H(W)$ and the root binary sum reduces to $(H(W)/h)D_H(V)$ modulo $h$. Since the root residue is a unit, $h=2$. At most one such first spare can occur by full-path valuation additivity.

The number of lifts outside the first spares is at most the number of losses, by summing balances. Inside each $V$ the tortoise lift count could in principle exceed $\delta(V)$, but in total the excess above $\max(0,\delta(V))$ is at most the number of losses, since the total lift count is at most $\sum_V\delta(V)$. A lift inside $V$ costs at most a factor $|V|<2H(V)$, and $\prod_V H(V)=H(W)<p$, with each $H(V)\ge2$. All remaining lifts (at most two) cost at most $|W|<4p$ by $D_H(W)/H(W)>|W|/(2H(W))$ from the local coefficient bound. This gives $\log T(W)=O(\log p)$.

For the lower bound start with $12$ of depth one, count two and binary sum five. Take $k$ shared wraps and add a tight factor of exponent $c\ge2$. The binary sum is $5+2(2k+c)$ and the tortoise count is $2+2k$. Every large odd prime therefore allows $\gg p$ distinct counts of order $p$ at this depth, as asserted.

## Scope

The upper proof depends on the depth of the reduced witness. It bounds every tree with that depth regardless of its construction history. The lower proofs use special families only. They show that additional spare levels are genuinely necessary to keep improving the typical asymptotic order, without deciding whether unrestricted depth suffices for a fixed positive coefficient on the $R$ scale.

## Checks

Run [growth.py](growth.py) with Python 3.9 or newer. The [output](growth.txt) checks the compressed code and the residue of its forest against direct cuts for 18,355 normalized hare-positive words through length eight. It includes 97,113 stopping tests on words with both counts positive and unit binary residue. Separate tests construct nine doubled seeds and apply four nested ordinary promotions interspersed with twelve shared wraps. These are diagnostics only. They do not prove the asymptotic estimates.
