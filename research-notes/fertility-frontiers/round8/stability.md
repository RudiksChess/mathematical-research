# What equality would force in the two trees

The [upper estimate](upper.md) has an inverse consequence. In particular it explains why a construction using many small primes and repeated maxima appears naturally. This statement does not assume a conjecture about the existence of extremizers.

**Stability statement.** Fix $0\le\theta<1$ and consider any sequence satisfying the root hypotheses of (1) for which
$$
 \log T(W)=\left(\frac1{4(1-\theta)}+o(1)\right)R(N).
$$
Use the same tree truncation, with $m$ small spare nodes on the frontier, product $P$ of their counts and $b$ large spare nodes. Then
$$
 H(W)=N^{1/2+o(1)},\qquad |W|=N^{1/2+o(1)},\qquad
 m\sim\frac{\log N}{2(1-\theta)\log\log N}.
$$
For each fixed $\epsilon>0$, all but $o(m)$ of these frontier nodes $V$ have the following properties simultaneously.

1. $H(V)$ is prime and lies between $(\log N)^{1-\theta-\epsilon}$ and $(\log N)^{1-\theta+\epsilon}$.
2. $V=Yv$ with unique maximum $v$, and the letter immediately to its left in $W$ is also $v$. The interval $Y$ is itself a positive tortoise node, with $D_H(Y)=H(V)$.

There are $(1+o(1))m$ large tortoise lifts, and all but $o(m)$ of them have length at least $N^{1/2-\epsilon}$. For an asymptotically extremal prime row these conclusions apply to the reduced word of the upper proof. The original witness can be longer.

**Proof.** Equality in the final quadratic forces $\alpha\to1/2$. Put $m_0=\log N/(2(1-\theta)\log\log N)$. Since the large lifts are at most $b+m\le(1+o(1))m_0$, $\log|W|\le(1/2+o(1))\log N$, and the contribution of small lifts is negligible, near equality forces $m\sim m_0$, the same asymptotic for the number of large lifts, and $\log|W|\sim(\log N)/2$. A fixed positive fraction of large lifts with lengths below $N^{1/2-\epsilon}$ would create a fixed proportional deficit.

**Where the length can occur.** For a large spare $V$ let $l_V$ be the total length of units charged to it. In the forest beginning at its children, descend through full nodes to the next spare nodes or units. By the table of Section 1, the product of child $F$-series dominates
$$
 P_V z^{l_V/2}
$$
coefficientwise. Indeed each full prefactor dominates one, each unit supplies its binomial lower bound, and at the next spare nodes the constant terms suffice for the product $P_V$ below $V$. Since $[u]F_V$ uses at least coefficient two of this product after multiplication by $z$, it is at least $P_V l_V^2/8$. To propagate this through each ancestor, retain constant terms on siblings. Full prefactors dominate one and the spare operator $S_j(zF)$ dominates $F$ coefficientwise for nonnegative $F$. The sibling constants along the path dominate $P/P_V$. Consequently
$$
 2N\ge D_H(W)\ge [u]F_W\ge P l_V^2/8 .
$$
Thus each such group contributes at most $N^{1/4+o(1)}$ length. There are only $N^{o(1)}$ groups and stopped small spares contribute $N^{o(1)}$ total length. Counting branching nodes as in Section 4, the units charged to the virtual parent must have total length $N^{1/2+o(1)}$. This is at most $4N/H(W)$, proving the asserted upper bound. The lower bound follows from $P\le H(W)$.

**Prime counts.** Write $d=1-\theta$. For every fixed $0<\xi<d$ the number of stopped spare counts with any prime divisor below $(\log N)^{d-\xi}$ is at most $K(\log N)^{d-\xi}=o(m)$ by the multiplicity bound in Section 3. Their other counts have logarithm at least $(d-\xi)\log\log N$. The average log count is $\log P/m\sim d\log\log N$. Thus the upper limiting proportion exceeding $(\log N)^{d+\epsilon}$ is at most $\xi/(\epsilon+\xi)$. Let $\xi$ tend to zero. Applying this with $\epsilon=d/4$ and taking $\xi=d/4$ in the small-divisor exclusion shows that all but $o(m)$ counts must be prime, since two surviving prime factors would already give exponent $3d/2$.

**Adjacency.** The interval lemma loses at most one lift per stopped spare, and loses none unless the smallest containing tortoise node starts to the left and ends at that spare's right endpoint. If $j$ of the stopped spares avoid this loss, the bound on large lifts improves to $b+m-j$. Hence $j=o(m)$. In the loss case the interval proof gives the immediately preceding equal maximum and a child $Y$ of the tortoise tree. The hare formula gives $D_H(Y)=H(V)$.

This also shows why the exterior unit lengths deserve separate attention. Almost all the length on the logarithmic scale must be supplied outside the large spare subtrees.
