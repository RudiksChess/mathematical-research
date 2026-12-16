# Why the unrestricted weighted catalogue diverges

**Rudik Rompich · adversarial computation and proof draft**

The [restricted upper argument](../upper-new.md) counts spare-tree codes, with weights paying for a necessary balance constraint. A tempting extension is to show that the sum of weighted inverse squares over all such formal codes converges. This fails even for bounded local data and at most two large children. Even [deleting repeated large siblings](twins.md) cannot rescue this particular overcount. The failure persists for **every** constant $0<\lambda\le1$ at the original catalogue cutoff $B=1024$.

The result concerns a precise overcount. It allows arbitrary hare-realizable local labels and discards the global tortoise and prime conditions. It counts different codes separately even when they give identical series. Its divergence is consistent with convergence after enforcing additional tests or identifying coincidences.

## 1. Statement and scope

Use $z=(1-u)^{-1}$, $C=1-u+u^2$, $L(P)=z(P-P(0))/u$ and the catalogue in [Section 1](../upper-new.md#1-encoding-a-spare-vertex). Small codes have $H\le B$. They are exactly the codes in [the original enumeration](../upper_new.py), with the redundant double lift on $z^2$ omitted. A small code has cap $a$ equal to the minimum of $1-j+\sum a_i$ and the mode cap. The mode cap is one for single lifts with $2j<d+\lfloor n/2\rfloor$ and zero otherwise.

Define a large code recursively. The root has a multiset of $d\le9$ children. Each child is a small code or a large code, and at most two are large. If two are large their codes **must differ**. Its label uses just one lift and has
$$
 0\le n\le119,\quad n\ne1,\quad 0\le j\le10,\quad
 0<d+\lfloor n/2\rfloor,\quad 2j\le d+\lfloor n/2\rfloor .
$$
Its output is $G=L(P)$ with $P=z^n C^j\prod_i G_i$, and $H=G(0)$ must exceed $B$. The labels are hare-realizable using the maximum possible number of constant leaves, descending disjoint alphabets and the full joins. In the equality case one has a two-root forest, $j-1$ ternary joins, and a doubled spare of type $(2,2)$. The inequality case uses one root, $j$ ternary joins and type $(1,1)$. In particular the subtraction in $L$ is well-defined with positive output at $0<u<1$. If there is a large child the output is automatically large, since
$$
 H=\left(n-j+\sum_i D_i/H_i\right)\prod_i H_i \ge 2\prod_i H_i
$$
by $D_i/H_i\ge2$ and the displayed constraints.

Give a large vertex weight $\lambda^{j-1-\sum_{\rm small}a_i}$ and let $W(T)$ be the product over all large vertices of its code $T$. These are exactly the upper argument's weights, allowing the tilt $\lambda$ to vary.

**Proposed theorem.** For every $0<\lambda\le1$,
$$
 \sum_{T\ {\rm large}} \frac{W(T)}{H(T)^2}=+\infty. \tag{1}
$$
In fact some fixed exponent strictly above two also diverges, even for the unweighted catalogue at $\lambda=1$. The upper theorem for each fixed branching depth survives this test. The divergence requires unbounded depth or, for other tilts, potential failure already on a path.

## 2. A lower recursion

Evaluate all series at $u=1/40$, and use $R=u/z$. Write
$$
 X=\sum_{i\ {\rm small}}\frac{\lambda^{-a_i}}{G_i(u)^2},
 \qquad Y=\sum_{T\ {\rm large}}\frac{W(T)}{G_T(u)^2}.
$$
Since $G_T(u)\ge H(T)$ it suffices to prove $Y=+\infty$. It is positive, for instance by taking six identical small children of count two and padding $n=100$, $j=0$. Assume $Y$ finite.

For any local set of children $G(u)=(P(u)-P(0))/R\le P(u)/R$. The resulting lower contribution therefore factors as the product of child activities times
$$
 w_{nj}=\lambda^{j-1} R^2 z^{-2n}C^{-2j}.
$$
With $r$ large children, summing over ordered tuples and dividing by $(d-r)!r!$ gives a **lower bound** for the unordered sum. Each multiset of multiplicities $m_i$ receives fraction $1/\prod_i m_i!$ of its actual term. The small and large classes are disjoint by count. The rooted multiset, $n$ and $j$ determine one formal code uniquely, so decompositions have no further multiplicity.

For $r=2$ exclude equal large children before dividing by two. Write $x_T=W(T)/G_T(u)^2$. The ordered sum over two distinct children is $Y^2-\sum_T x_T^2$. For $0.35\le\lambda\le1$ each $x_T$ is at most $1/25$. Indeed $W(T)\le H(T)^{\log_2(1/\lambda)}$ by induction since each spare increases the product of child counts by at least two, and $a_i\le1$ for small codes. Hence
$$
 x_T\le H(T)^{\log_2(1/\lambda)-2}\le (5/7)^{10}<1/25
$$
by $H(T)>2^{10}$. Thus the distinct-child sum is at least $\max(0,Y^2-Y/25)$. For $\lambda<0.35$ the linear term will suffice.

For $r=0$ a root may be small. Subtract the charge
$$
 B_* = \sum_{\substack{\text{all small single-lift codes}\\
                         \text{with input }P}}
                \frac{\lambda^{j-1-\sum_i a_i} R^2}{P(u)^2}.
$$
This even removes charges for labels outside the finite bounds above. It covers every excluded term since all children of a small root are small. The cap at that root is deliberately **not** applied in $B_*$, as the correction must cancel the untruncated large-root weight. For $0.35\le\lambda\le1$ this gives
$$
 Y\ge A_0+A_1Y+A_2\max(0,Y^2-Y/25),\qquad
 A_r=\sum_{\substack{d,n,j\ {\rm allowed}\\d\ge r}}
      w_{nj}\frac{X^{d-r}}{(d-r)!r!}-[r=0]B_* . \tag{2}
$$
Every sum uses nonnegative terms prior to the finite subtraction. Equivalently, one may first use finitely many eligible children and pass to increasing limits.

For $\lambda=3/4$, [the certificate](pressure.txt) gives $X\ge2.382$, $B_*\le0.159$ and
$$
 Y\ge 0.383+0.567Y+0.294(Y^2-Y/25) .
$$
After subtracting $Y$, the quadratic has negative discriminant and positive leading coefficient. This contradiction proves (1) for the original tilt.

## 3. Uniformity and verification

Run **python3 -B audit/pressure.py** from the typical-quarter directory. The [script](pressure.py) uses no third-party dependencies. It re-enumerates the small catalogue by exact truncated Taylor products and separately computes an interval enclosing each $G_i(1/40)$. The two computations serve different roles, since the Taylor polynomial alone would underestimate the evaluation. Intervals have endpoints in $10^{-55}\mathbb Z$ and all arithmetic is rounded outwards. The lower bounds for $X$ use upper endpoints. The upper bounds for $B_*$ use lower endpoints. The script checks positivity and counts 703,981 small codes.

For completeness, the small enumeration starts with no children and then designates the greatest child, breaking ties by creation index. Remaining indices are chosen in nondecreasing order with repetition up to that index. A product with $d$ children and first two coefficients $h,D$ has first-lift count $D+(n-j)h\ge D-\lfloor d/2\rfloor h$. The latter lower bound increases on adjoining a child, since the derivative ratio of each child is at least two and its count is at least two. All children have count at most half that of the parent. Thus descending to a child requires only two additional Taylor coefficients, and the length $2+2\lfloor\log_2(B/H)\rfloor$ suffices. At fixed $j$, $n\ge\max(0,4j-2d)$ and $n\le\lfloor(B-D)/h\rfloor+j$ for a small first lift. The lower endpoint minus $j$ increases past $d/2$. Also $d\le\log_2 B$, so $j>B$ is excluded by the same bounds. A double lift has count at least that of the first. These facts justify the pruning and catalogue construction.

On each tilt interval $[l,h]$, use the endpoint minimizing each power $\lambda^{-a_i}$ for $X$ and maximizing the powers for $B_*$. Independently bound $\lambda^{j-1}$ from below in each $w_{nj}$. For $0<\lambda\le0.35$ we need only $A_1$ and obtain $A_1\ge1.585$. The contribution from roots with just one large child gives $Y\ge A_1Y$, impossible since $Y>0$. No exclusion is used on this interval. For the remaining 65 intervals of length $0.01$ the program uses the rounded lower coefficients $a,b,c$ for $A_0,A_1,A_2$. Replacing $A_2$ by $c$ is valid because the maximum in (2) is nonnegative. The program certifies $a,c>0$ and
$$
 \min(b-c/25-1,0)^2-4ac \le -31706711/156250000 < 0.
$$
For $b-c/25\ge1$ the inequality in (2) is already impossible directly. The finite certificate therefore rules out a repair by changing the tilt alone.

## 4. A strict excess over quadratic growth

There is room to raise the exponent. Replace the inverse squares in $X,Y,B_*$ and $w_{nj}$ by inverse powers with exponent $\sigma\ge2$, keeping the weights. The correction $1/25$ for unequal children remains valid because individual evaluated activities can only decrease. All lower and upper coefficient bounds before rounding are finite sums of continuous functions of $\sigma$. This applies separately to each of the finitely many tilt intervals, using the same endpoints for the tilt factors. On the first interval $0<\lambda\le0.35$ use only the lower bound for the linear coefficient, again continuous, with no negative power evaluated at zero. The strict inequalities obtained at two therefore persist for some common $\sigma>2$. The rounding in the certificate is used only to establish strictness at two.

In particular take $\lambda=1$. There is a $\delta>0$ such that for arbitrarily large $M$ the number of these formal codes of count at most $M$ exceeds $M^{2+\delta}$. Otherwise with $\delta=(\sigma-2)/2$ the inverse $\sigma$-power sum converges by summing dyadic intervals. The number in each bounded range is finite by the count increase and finite local alphabet. There are at most $M^2$ possible pairs of count and residue through $M$, even allowing composite counts. Thus any attempt to use this full catalogue must address the surplus of codes, whether by eligibility tests or by counting coincidences.

## 5. Implications for unrestricted branching

The elementary product over child multisets in [the earlier bounded-depth proof](../branching.md) holds at each finite depth. Passing to all depths with a uniform finite total would contradict (1) for these formal codes. The obstruction is already present with at most two large children at a vertex, so capping only large fan-out at two does not fix this particular estimate.

The most direct escape is to impose the [minimum defect test](../structure.md) before summing, keeping track of the availability of a donor. Another escape is to quotient codes by their series or by the offsets that survive at prime counts. Neither follows from this divergence. No claim about divergence for tortoise-positive codes, prime outputs or distinct prime residues is made.
