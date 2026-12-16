# From five-factor hits to distinct offsets by arithmetic projections

**Rudik Rompich · proposed reduction for review**

The [five-pool construction](../five.md) asked for a prime placement estimate and a determinant collision estimate. For a positive exponent we can drop the second requirement, at a cost in the exponent. The argument below uses the method of [Katz and Tao, Sections 2–3](https://arxiv.org/pdf/math/0102135#page=3), specialized to five consecutive projections. It does **not** bound the original collision count. The remaining problem is to produce sufficiently many prime rows with enough hits.

The [later audit](../high/README.md) checks the finite inequality in Lean with just four slopes and proposes a separate improvement with six.

## 1. A local change of word

Write $G_W=\sum_{i\ge0}c_i u^i$ for the hare weak cut series, so $c_i$ sums the products of hare counts over decompositions into $i+1$ consecutive pieces allowing empties. Write $H,D,E$ for the first three coefficients. Set
$$
 z=(1-u)^{-1},\qquad C=1-u+u^2,\qquad K=zC=1+u^2 z.
$$
Each local label word $W=Y m$ has a fresh maximum $m$ and a nonempty prefix $Y$ positive under both hare and tortoise. Call it a donor. We exhibit two ways to transform it. Both preserve positivity for the two maps, keep multiplicity at most two and leave its spare subtree in place.

* Join $W$ to a doubled singleton on a lower alphabet by a fresh maximum. This is a full binary join with series $z^3 G_W$.
* Use the word $m\,Y\,m\,t\,M\,M$ where $t$ is below every old letter and $M$ is above all of them. Under hare the three blocks before $MM$ are $m$, $Y m$ and $t$. No positive hare interval crosses the first boundary because it would end below its maximum or include both separated copies of $m$. The last boundary is a descent to a new minimum. The [full ternary rule](../../../round8/upper.md#1-local-computations) gives series $z^4 C G_W=z^3 K G_W$. For tortoise the prefix $mY m$ is positive by splitting at its two maxima into $m$ and $Y$. Appending $tM$ is a separated binary join. The second $M$ preserves tortoise positivity by the adjacent double-maximum rule.

In particular, all new hare nodes above the donor here are full, and the added constant leaves are not spare. The extra occurrence of $m$ lies outside the original donor block. These statements explain why replacing the **final** fresh lift of the full witness by a doubled lift is unnecessary and would not give the required form of witness.

Take a product of five donors, shifted by $z^s$ with $s\ge17$. Such shifts occur at every sufficiently large hit of the five-pool construction since $s\asymp X^{0.195}$. Transform each donor separately, choosing the second operation on the first $j$ donors. Join the results on descending disjoint alphabets by fresh binary maxima, then use the remaining tight padding $s-15\ge2$. Any such padding is available as a sum of twos and threes. The prefix series is exactly
$$
 K^j z^s \prod_{i=1}^5 G_{W_i},\qquad 0\le j\le5.
$$
Its first three coefficients are $b,p,E_0+jb$, where $b$ is the original product count, $p$ the hit and $E_0$ the original second coefficient. A fresh last maximum gives the required witness for each nonzero offset. The five original spare subtrees survive, including any protection from pruning by their different shapes. This uses only the explicit joins and the local identities, independently of the exact packing characterization.

## 2. A five-projection inequality

At a fixed prime $p>3$, write $F(p)$ for the number of hitting tuples. Distinct hits have distinct positive $b<p$. Indeed, $b$ specifies the five primes by the disjoint pool intervals. At a prime factor $h$ the hit forces the derivative residue $d_h\equiv p(b/h)^{-1}\pmod h$. There is only one label per such residue. Let $S$ be the set of nonzero offsets realized by the transformed tuples at this prime. Then
$$
 \boxed{\,F(p)^4\le (|S|+1)^7.\,} \tag{1}
$$

Here is a direct finite-field proof with no assumption on how the offsets overlap. In $\mathbb F_p$ form a set $G$ of pairs $(x,d)=(E_0\bmod p,b\bmod p)$, one pair per hit. The coordinate $d$ identifies the pair. All five projections $\pi_i(x,d)=x+id$, $0\le i\le4$, have images in $S\cup\{0\}$ by Section 1. Put $m=|S|+1$.

Form $V$ of triples $(x,d,e)$ with $(x,d),(x,e)\in G$. Cauchy–Schwarz gives $|G|^2\le m|V|$. On $V$ set
$$
 \nu=x+2d+e,\qquad A=(x+3d,x+3e),\qquad B=(x+4d,x+2e).
$$
Both $A$ and $B$ determine $\nu$, by $3\nu=2A_1+A_2$ and $2\nu=B_1+B_2$. Jointly $A,B$ determine the triple, since $d=B_1-A_1$, $e=A_2-B_2$. Also $\nu$ together with $x+2d$ determines $e$, hence $x$ by injectivity of the direction in $G$, and then $d$.

For a fiber $V_t=\{\nu=t\}$ write $a_t=|A(V_t)|$ and $b_t=|B(V_t)|$. We have
$$
 |V_t|\le\min(m,a_t b_t)\le\sqrt{m a_t b_t}.
$$
The images for different $t$ are disjoint separately for each map. Thus $\sum a_t,\sum b_t\le m^2$. A second Cauchy–Schwarz inequality gives $|V|\le m^{5/2}$ and $|G|\le m^{7/4}$, proving (1). If $F(p)>0$ and $p>5$, a single six-term progression already gives at least five nonzero offsets. This is a specialization of the vertical-pair argument of Katz and Tao. Their original [Theorem 1.1](https://arxiv.org/pdf/math/9906097#page=1) has a different list of projections. The identities above justify the consecutive slopes directly.

## 3. Consequences for prime placement

Keep the notation $M=\sum_u 1/b_u\asymp X^\gamma$, $F(n)$ and $T$ from [the five-factor note](../five.md#2-where-prime-placement-and-collisions-remain-open). Denote by $U_*(X)$ the sum over $X<p\le2X$ of $|S|/p$ with $S$ defined separately at each prime as above. If
$$
 \sum_{X<n\le2X}(F(n)-M)^2=o(X M^2/\log X), \tag{2}
$$
then at most $o(X/\log X)$ integers in the interval have $F<M/2$. By the prime number theorem, $\gg X/\log X$ primes remain. For each, (1) gives $|S|\ge(M/2)^{4/7}-1$. Consequently
$$
 U_*(X)\gg X^{4\gamma/7}/\log X .
$$
This conclusion needs only $\gg X/\log X$ primes with $F(p)\ge M/2$. A mean over primes alone need not give that many rows. The first test on $R_+$ in the five-factor note implies (2). The [thinned calculation](../thin.md) allows restriction to distances four and five at the smallest exponent. No assumption on $C$ enters.

| Label exponent $\alpha$ | $\gamma$ | $4\gamma/7$ | Distances left for the centered test after existing bounds |
|---:|---:|---:|---|
| 0.05192 | 0.0417956 | 0.0238832 | 2–5 |
| 0.02980 | 0.0239890 | 0.0137080 | 3–5 |
| 0.00372 | 0.0029946 | 0.0017112 | 4–5 |

If desired, the exclusion of **all** alternative prefixes of count $\le p^{13/150}$ from [the five-factor argument](../five.md#2-where-prime-placement-and-collisions-remain-open) still applies under the tilted catalogue bound. Delete the affected tuples before applying (1). For each of the six variants use $N_{u,j}=N_u+2j b_u^2$ in the determinant comparison. It is still a unit modulo $b_u$. The number of tuple-prime hits removed is $O(X^{0.805+\gamma+(13/150)\sigma})=o(XM/\log X)$ for $\sigma<9/4$. Thus only $o(X/\log X)$ primes lose more than $M/4$ hits, and (1) applies to the remaining hits on each good row. No conclusion about necessity of $b>p^{4/5}$ follows.

## 4. Checks and scope

[Direct recursion](check.py) checks both transformations through degree five on 401 donors. The [two fixtures](examples.py) give simultaneous prime hits at $140458245779$ with a shared prime factor and $159135589427$ with none. In both examples the two product counts exceed $p^{4/5}$. For each tuple the program recomputes all six prefix series through degree two, checks the five nearest spare counts, checks positivity and verifies the fresh lift. It also tests the projection identities for all $7^5$ assignments of intercepts to five fixed directions modulo seven. See [output](check.txt). The examples have small local factors and do not test asymptotic marker density.

[Analytic estimates and literature](sieve.md) · [Five-pool setup](../five.md) · [Project overview](../../README.md)

The word construction and inequality (1) are finite arguments. The asymptotic application depends on the proposed label supply and a prime placement estimate. Even if these hold, the resulting exponent concerns large-prefix witnesses and is below the separate proposed lower bound on unrestricted offsets. OpenAI Codex assisted with research, calculations and writing. No priority or independent verification is claimed.
