# How prime exponents control the cost of tortoise lifts

Written proof for review. The main ideas of the valuation and interval comparison come from Neon's referee report §4.3. This version works with a single reduced root, explicitly charges the lengths of units and allows increasing prime exponents. We use Lemmas 3–6 and Proposition 7 of the [prime-row manuscript](../../../publications/prime-rows/main.tex).

## Statement

Write $R(N)=(\log N)^2/\log\log N$ with natural logarithms. Suppose $W$ is nonempty with every multiplicity at most two, $0<H(W)\le N$, $D_H(W)\le 2N$, and $T(W)>0$. For a prime $q$ put
$$
 v_q(G)=\min_{j\ge0}(j+\nu_q([u^j]G)),\quad \nu_q(0)=+\infty.
$$
If $\max_q v_q(G_W^H)\le(\log N)^{\theta+o(1)}$ for fixed $0\le\theta<1$, then
$$
 \log T(W)\le\left(\frac{1}{4(1-\theta)}+o(1)\right)R(N). \tag{1}
$$
All estimates are uniform for a given bound on the root valuations.

For a prime row $p$, consider $t>1$ and apply Proposition 7. In its first case take $W=U$. Then $D_H(W)=p$ and $H(W)\le p/2$. In the second case the original word is $Xmm$ with $X$ nonempty and at most two hare blocks. Take $W=Xm$. The fresh-maximum identities give
$$
 T(W)=t,\quad H(W)=C_1^H(X)>0,\quad
 D_H(W)=C_2^H(X)+C_1^H(X)=p+H(W).
$$
Here $C_2>C_1$ since each positive decomposition into one or two nonempty factors has strictly more placements in three slots than in two. Thus in both cases $H(W)<p$, $D_H(W)<2p$ and the two are coprime. Every root valuation is at most one. Taking $N=p,\theta=0$ proves the upper constant $1/4$ for $\log M(p)$, and also for $\log|\mathcal J_p|$ since $|\mathcal J_p|\le M(p)+1$.

## 1. Local computations

Use $G=G^H$ for weak cuts, $z=(1-u)^{-1}$ and $F=G/z$. The hare tree of a positive word has leaves $m,mm$. At a nonconstant node $V=Ym^a$, $a=1,2$, $m$ is the maximum and the children are the $r$ maximal positive blocks $B_i$ of $Y$. Set $\Delta=a+1-r$. Call the node full for $\Delta=0$ and spare otherwise. Set $\Delta=0$ on leaves. Write $F_i=F_{B_i}$, $h_i=H(B_i)$, and $S_j(P)=\sum_{k\ge0}[u^{k+j}]P\cdot u^k$.

Every positive factorization refines the maximal blocks. Consequently $G_Y=(u/z)^{r-1}\prod_iG_{B_i}=u^{r-1}z\prod_i F_i$ by cutting after each last nonempty left piece. With one terminal maximum $F_V=S_1(G_Y)$. With two,
$$
 F_V=S_2(G_Y)+uz S_1(G_Y).
$$
Indeed if both maxima are in the same factor, stripping them adds two cuts and arbitrary trailing empty slots give $z$. If separate, stripping the first adds one cut and $j\ge1$ subsequent slots give $j$ placements for the last copy, producing $uz^2$ before division by $z$. Substitution gives
$$
\begin{array}{c|l}
(a,r)& F_V\\ \hline
(1,2)&zF_1F_2\\
(2,3)&(1+uz^2)F_1F_2F_3\\
(1,1)&S_1(zF_1)\\
(2,1)&S_2(zF_1)+uz S_1(zF_1)\\
(2,2)&S_1(zF_1F_2)+uz^2 F_1F_2.
\end{array}
$$

These formulas have four consequences.

* Coefficientwise $F_V\succeq z^{(|V|+1)/2}$. The leaves give $z,z^2$. In the full rows add the child exponents and use the displayed prefactor. In the spare rows $S_j(z^\beta)\succeq z^\beta$ for $\beta\ge1$, since the coefficients are nondecreasing. The exponent $1+\sum_i(|B_i|+1)/2$ suffices. In particular $[u]F_V\ge(|V|+1)/2$ and $C_k(V)\ge(|V|/(2k))^k$ for $k\ge1$ by the binomial series. At each spare node $H(V)>|V|/2$ by reading the shifted coefficients of $z\prod F_i$ (for $(2,1)$ even its first coefficient suffices).
* At every node $H(V)\ge\prod h_i$, with equality at full nodes. At spare nodes $H(V)\ge2$, by placing the child blocks in the available slots. Thus any antichain has product of counts at most the root count.
* $C_j(V)\ge C_{j+\Delta}(B_i)$ for every child. At full nodes $F_V\succeq F_i$. At spare nodes the shifted product in the table dominates $S_\Delta(G_{B_i})$ since the other constant terms are at least one, and $G_V=zF_V\succeq F_V$.
* $v_q(G_V)\ge\sum_i v_q(G_{B_i})-\Delta$. Indeed multiplication adds orders, multiplication by $z$ preserves them and $S_j$ loses at most $j$. To see exact additivity, the initial form of a nonzero series $\sum c_j u^j$ of order $d$ is the nonzero polynomial $\sum_{j+\nu_q(c_j)=d}\overline{c_j/q^{d-j}}X^{d-j}Y^j$ over $\mathbb F_q$. Initial forms multiply since this polynomial ring is a domain. Addition cannot lower the smaller order.

## 2. Comparing the two trees

In the tortoise tree a doubled maximum gives $AmBm\mapsto(Am,B)$, a unique maximum with two blocks gives $ABm\mapsto(A,B)$, and a unique maximum with positive nonempty prefix gives the lift $Ym\mapsto Y$. Empty words and singletons terminate the recursion. By Lemma 5 the number of lifts is exactly the balance $\delta$ (ascents minus descents). Each lift multiplies the count by at most the node length, and the other steps multiply child counts.

**Interval lemma.** A spare hare node $V=W[a:b]$ contains at least $\delta(V)-1$ complete tortoise lifts. Intervals are half open.

If $a>0$, the preceding letter $x=W[a-1]$ is the end of a hare block $E$ immediately before a sibling having $V$ as a prefix. To find it ascend until the first strict decrease in left endpoint. If $x<\max V=m$, the entire block $E$ fits into a spare slot before the children of $V$. Then $EV$ is positive, contradicting maximality of the sibling blocks. Thus $x\ge m$.

No tortoise node starting left of $a$ can end at a position strictly between $a$ and $b$. It would contain $x$ and end below $m$, except if it ends after the penultimate letter of a doubled terminal run. In that exception $x>m$ since there are only two copies of $m$.

Take the smallest tortoise node containing $V$. If it starts left of $a$ it must end at $b$. Otherwise a lift still contains $V$ in its child, and a split either leaves $V$ in one child or violates the preceding exclusion. At endpoint $b$ the neighbor $x$ must equal $m$, so the doubled-maximum split leaves $V$ minus its final letter as a child. Its balance is $\delta(V)-1$ since the final step was an ascent.

If the smallest node starts at $a$ and ends at $b$, all $\delta(V)$ lifts are present. If it extends farther, split it at an interior point of $V$ by minimality. A doubled-maximum split would end the left child at a letter at least $m$ strictly inside $V$, hence at the first of two terminal copies of $m$. Its other maximum outside $V$ would be a third copy. Thus it splits at a strict descent between two tortoise blocks. Retain the left child and repeat on the smallest descendant containing the remaining suffix through $b$. It starts exactly where the retained piece ends. This terminates with a partition into complete tortoise nodes separated by descents. The sum of their balances is at least $\delta(V)$, proving the claim.

## 3. A bound on the number of expensive lifts

Let $S=\lfloor(\log\log N)^2\rfloor$ and $L=2(S+1)(2N)^{1/(S+1)}$. A node in either tree is large if its length exceeds $L$. A hare node with total $\Delta$ at least $S$ on its strict ancestors has $C_{S+1}\le D_H(W)\le2N$ by the shift bound and monotonicity of weak cut counts. Hence its length is at most $L$. At a fixed total below $S$, large spare nodes form an antichain, each with count greater than $L/2$. There are at most $S+1$ of them at that total. The overall number $b$ of large spare nodes is $O(S^2)$.

In the hare tree stop at the first unit (count one) or the first small spare node on each branch. This reaches every branch since constant leaves are units. Let $m$ be the number of stopped spare nodes, and $P=N^\alpha$ the product of their hare counts, $0\le\alpha\le1$. Every prime $q$ divides at most
$$
 K=\left\lceil\max_q v_q(G_W)+2b+1\right\rceil
$$
of those counts, by summing the valuation inequality above the stopped nodes. Choose one prime divisor of each such count. No prime appears more than $K$ times, so
$$
 \alpha\log N\ge K\log((\lfloor m/K\rfloor+1)!).
$$
If $m<\log N/(\log\log N)^2$ the following bound is automatic. Otherwise $\log(m/K)\ge(1-\theta-o(1))\log\log N$ and $m/K\to\infty$, so Stirling gives
$$
 m\le\left(\frac{\alpha}{1-\theta}+o(1)\right)\frac{\log N}{\log\log N}.
$$

At a nonconstant hare node the balance is the sum of the child balances plus $2-r$. This adds at most one at a spare node and at most zero at a full node. Stopped units have nonpositive balance by Lemma 4. Thus $\delta(W)\le b+\sum_V\delta(V)$ over the stopped spare nodes. The interval lemma counts at least $\sum_V(\delta(V)-1)$ small tortoise lifts on disjoint intervals. Hence at most $b+m$ tortoise lifts are large.

## 4. A length estimate and the constant

Set $f(Y)=[u]F_Y/H(Y)$. At full nodes $f=1+\sum_i f(B_i)$ by the table. At a spare node $V$, $H(V)\ge(\prod h_i)\sum_i f(B_i)$ by the shifted term, using monotonicity of $z\prod F_i$. Every unit $E$ has $f(E)\ge |E|/2$.

Assign each stopped unit to its nearest strict large spare ancestor, or to a virtual parent of the root. For the virtual parent begin at the root. For a real parent begin at all its children. In each forest descend only through full nodes until reaching units or further spare nodes. This partitions the stopped units by the assignment. The virtual parent's total assigned length is at most $2f(W)\le4N/P$. For a real parent $V$ let $P_V$ be the product of the stopped spare counts below it. Its child product is at least $P_V$, while $H(V)P/P_V\le N$ by the antichain inequality. Its assigned length is therefore at most
$$
 2\sum_i f(B_i)\le 2H(V)/P_V\le 2N/P .
$$
The stopped spare nodes contribute length at most $mL$. In the truncated tree every unary node is a large spare and the number of branching nodes is less than the number of leaves. Each internal node contributes at most two letters beyond its children. With the number of stopped units bounded by their total length, we obtain
$$
 |W|\ll mL+(1+b)N/P+b,\qquad
 \log|W|\le (1-\alpha+o(1))\log N .
$$
Finally $\delta(W)\le\log_2 N$ by Lemma 4. Small tortoise lifts cost at most $\delta(W)\log L=o(R(N))$ in total logarithmic growth. The large ones cost at most $(b+m)\log|W|$. Thus
$$
 \log T(W)\le \left(\frac{\alpha(1-\alpha)}{1-\theta}+o(1)\right)R(N).
$$
Maximize over $0\le\alpha\le1$ to get (1).
