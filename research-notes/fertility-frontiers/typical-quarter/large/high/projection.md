# Checking the projection and using all six slopes

**Rudik Rompich · research draft**

I find no counterexample to [the projection argument](../projections/README.md). The exact finite inequality follows with **four** of the supplied slopes. A separate argument below uses all six to improve the exponent from $4/7$ to $82/143$. Only the first of these claims has been checked in Lean. Both take as input a direction set with at most one selected intercept per direction.

## 1. What Lean certifies

Let $D$ be a finite set of directions in an integral domain where two and three are nonzero. For each $d\in D$ choose an intercept $x(d)$ and write $\pi_i(d)=x(d)+id$. If $\pi_i(D)\subseteq S_i$ then [Projection.lean](Projection.lean) proves
$$
 |D|^4\le |S_0|^2 |S_2|^2 |S_3|^2 |S_4|.
$$
The proof via equal-intercept pairs in the earlier note uses $S_0$ for the first Cauchy–Schwarz bound. Each fiber of $\nu$ has size at most $|S_2|$. The two image budgets in the second Cauchy–Schwarz bound are $|S_3|^2$ and $|S_4||S_2|$. The mixed inequality follows. The Lean proof also derives $|D|^4\le(|S|+1)^7$ if all nonzero outputs for these slopes belong to $S$. From the repository root, run

```sh
cd formalizations/prime-quarter
lake env lean ../../research-notes/fertility-frontiers/typical-quarter/large/high/Projection.lean
```

The [axiom report](projection-lean.txt) uses the installed mathlib dependencies. It does not verify word operations, prime placement, or the asymptotic transfer.

## 2. An estimate with a dilated difference

The following auxiliary proof uses a dense bipartite graph argument in the spirit of [Balog–Szemerédi–Gowers](https://arxiv.org/pdf/1001.1980#page=3) and a [Plünnecke growth estimate](https://arxiv.org/abs/1101.2532). We supply the details because a standard bound for restricted **undilated** differences would be insufficient.

Let $A,B,C$ be finite subsets of an abelian group, each of size at most $N\ge1$. Suppose a graph $G\subseteq A\times B$ has $u+v\in C$ for every edge and $v-2u$ is injective on the edges. Then
$$
 |G|\ll N^{41/21}. \tag{1}
$$

**Proof.** Write $|G|=\delta N^2$ and assume $\delta>0$. Remove left vertices of degree below $\delta N/2$, keeping at least $\delta N^2/2$ edges. Choose a random right vertex uniformly after padding the right side to $N$ with isolated vertices. Let $U$ denote its neighborhood. Call an ordered pair of surviving left vertices bad if it has fewer than $\tau=\delta^2N/64$ common neighbors. For the count $b(U)$ of bad ordered pairs in $U^2$, we have
$$
 \mathbb E |U|^2\ge\delta^2N^2/4,\qquad \mathbb E b(U)\le N^2\tau/N.
$$
Thus some $U$ has $|U|^2-8b(U)\ge\delta^2N^2/8$. Remove vertices with more than $|U|/4$ bad partners inside $U$ to get $X$ of size at least $|U|/2\gg\delta N$.

For $u,w\in X$ at least $|U|/2$ choices $z\in U$ make both pairs $(u,z),(z,w)$ good. Choose one common neighbor $v$ of $u,z$ and one common neighbor $v'$ of $z,w$. The resulting quadruple
$$
 (u+v,\ z+v,\ z+v',\ w+v')\in C^4
$$
determines $u-w$ by alternating addition, and for fixed endpoints recovers $v,z,v'$ successively. Fix one endpoint pair per difference. Each difference therefore consumes at least $|U|\tau^2/2$ distinct quadruples, giving $|X-X|\ll N\delta^{-5}$.

For clarity, $|3X|\le |X-X|^3/|X|^2$, where $3X=X+X+X$. Choose a nonempty $Z\subseteq-X$ minimizing $K=|Z+X|/|Z|$, so $K\le|X-X|/|X|$. For any finite set $P$, add the translates $Z+p$ in order. If $Z_0\subseteq Z$ consists of the points whose translates are already covered, then $Z_0+X+p$ is already covered by the corresponding earlier translates of $Z+X$. The cost of the new translate upstairs is at most $|Z+X|-|Z_0+X|\le K(|Z|-|Z_0|)$. Summing gives $|Z+X+P|\le K|Z+P|$. Iterating yields $|3X|\le |Z+3X|\le K^3 |Z|$, proving the claimed bound. In particular $|3X|\ll N\delta^{-17}$.

Restrict the graph to the left side $X$. It retains at least $\delta N|X|/2$ edges. Discard right vertices with fewer than $\delta|X|/4$ neighbors in $X$, retaining $\gg\delta^2N^2$ edges. For each retained edge $(u,v)$, every neighbor $w\in X$ of $v$ gives a representation
$$
 v-2u=(w+v)-(w+u+u)\in C-3X.
$$
There are $\gg\delta^2 N$ distinct pairs of summands per edge. No pair represents the targets of two different edges, by the injectivity hypothesis. Hence $\delta^4N^3\ll |C||3X|\ll N^2\delta^{-17}$. Rearranging proves (1).

## 3. Using all six projections

Work over $\mathbb F_p$ for $p>3$. Suppose $\pi_0,\ldots,\pi_5$ all have images of size at most $m$. Form pairs $(d,e)\in D^2$ with
$$
 a=\pi_1(d)=\pi_1(e).
$$
Denote this pair set by $V$. Then $|D|^2\le m|V|$. On $V$ set $\nu=a+d+2e$. The following identities give three separate encodings of the same scalar.
$$
 \nu=-\pi_0(d)+2\pi_2(e),\qquad
 2\nu=\pi_3(d)+\pi_5(e),\qquad
 3\nu=\pi_4(d)+2\pi_4(e).
$$
For $V_t=\{\nu=t\}$ the value $\pi_2(d)=a+d$ determines $e$ by subtraction and division by two. Then $\pi_1(e)$ gives $a$, which gives $d$. Thus $|V_t|\le m$.

Let $N_t$ be the largest of the three image sizes of $\pi_i(d)$ on $V_t$ for $i=0,3,4$. By the three identities, each corresponding **pair** of projections belongs to just one fiber, so $\sum_t N_t\le3m^2$. On this fiber take the graph
$$
 (u,v)=(-\pi_0(d),4\pi_3(d)).
$$
Its restricted sum is $3\pi_4(d)$ and its dilated difference $v-2u$ is $6\pi_2(d)$. The latter is injective inside the fiber as above. In particular the graph itself has exactly $|V_t|$ edges. It is important that $v-u$ is generally **not** $6\pi_2(d)$. The use of a dilated difference in (1) is essential here.

Taking $\beta=41/21$ and using (1) on the nonempty fibers,
$$
 |V_t|\ll\min(m,N_t^\beta)\le m^{1-1/\beta}N_t.
$$
Consequently $|D|^2\le m|V|\ll m^{4-1/\beta}$, so
$$
 \boxed{|D|\ll m^{143/82},\qquad |S|+1\gg |D|^{82/143}}
$$
when $S$ contains all nonzero outputs. This uses the [Katz–Tao vertical-pair method](https://arxiv.org/pdf/math/0102135#page=4). The change of fiber to the common ordinate at slope one permits a third projection pair.

The implicit constant can be removed. Repeat the proof with $D^k$ and coordinatewise intercepts in the additive group of $\mathbb F_p^k$. The scalar maps used in the proof stay invertible, the graph estimate has absolute constants, and each projection image has size at most $m^k$. Thus $|D|^k\le C m^{143k/82}$ for an absolute $C$ independent of $k$. Taking $k$th roots and passing to the limit gives $|D|^{82}\le m^{143}$ exactly.

## 4. Checks and scope

For the [five-pool application](../five.md), every hitting tuple determines $b$ and hence a direction modulo $p$, since $0<b<p$. At a fixed $p$ two tuples of equal product have the same five primes by factorization and disjointness of the pools. The derivative residue condition fixes one label at each prime. This justifies the single-intercept hypothesis, which would fail if labels of the same prime and residue were counted separately. The upper limit on the number of tuples cannot be replaced by a bound on the number of words without this hypothesis.

Let $M\asymp X^\gamma$ with $\gamma>0$. Under the [original placement test](../projections/README.md#3-consequences-for-prime-placement), all but $o(X/\log X)$ integers in the dyadic interval have $F(n)\ge M/2$. Thus $\gg X/\log X$ primes have $|D|\ge M/2$. The additive one above is negligible, so the six-projection estimate would give reciprocal mass $\gg X^{82\gamma/143}/\log X$. Removing $o(XM/\log X)$ tuple-prime hits in advance still leaves this order of magnitude, since only $o(X/\log X)$ primes lose more than $M/4$ hits. The argument does not prove prime placement. Heavy concentration on rare rows could invalidate any inference from the first moment alone.

The [finite tests](projection.py) exhaust $5^5$ graphs on five directions modulo five and $7^5$ graphs on five fixed directions modulo seven. In 2,737 of the latter graphs, at least one fiber fails injectivity of the **undilated** difference $v-u$. All passed the dilated test. The mixed inequality of Section 1 fails in characteristics two and three on the full direction set with all intercepts zero, which confirms the need for care about those assumptions. Run `python3 -B projection.py` and compare with [the output](projection.txt).
