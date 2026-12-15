# A direct upper bound on prime rows

This proof adapts [the two-tree estimate](../round8/upper.md) and [the primorial refinement](../round9/inverse.md) to the original double-occurrence word. It needs no reduction across a boundary. In particular, the binary cut sum of the original word need not be bounded. The tree and cut identities below use the conventions of [the prime-row manuscript, Sections 2–3](../../../publications/prime-rows/main.tex).

Write $q_i$ for the $i$th prime, $S(j)=\sum_{i=1}^j\log q_i$, $S(0)=0$ and
$$
 \Psi(t)=\max_{j\ge0,\ j\text{ integral}}j(t-S(j)).
$$
If $p$ is prime, $t=\log p$ and $w$ is double-occurrence with $H(w)=p$ and $T(w)>0$, then
$$
 \log T(w)\le \Psi(t)+O(t^{11/6}). \tag{1}
$$
The constant is absolute as $p\to\infty$. This also bounds the logarithms of the maximum and cardinality of a nonempty prime row, whenever defined, since the counts are nonnegative integers and the cardinality is at most one plus the maximum. In particular both upper coefficients are at most $1/4$ in the scale $t^2/\log t$.

## 1. The two trees

All words below have multiplicities at most two. For either count $F=H,T$, set $F(\varnothing)=1$, write $C_j^F$ for the sum of products over weak cuts into $j+1$ ordered factors, and $G^F=\sum_{j\ge0} C_j^F u^j$. Write $z=(1-u)^{-1}$. Positivity refers to the count in use. A positive word ends in its maximum. The inverse root recurrence at a final maximum $m$ sums $F(A)F(B)$ over $AB$ equal to the prefix before that maximum, with $m$ excluded from $A$ for hare and from $B$ for tortoise. This follows by splitting the input at its first or last maximum, respectively. In particular, for $Y$ below $m$,
$$
 H(Ym^a)=C_a^H(Y)\quad(a=1,2),\qquad T(Ym)=C_1^T(Y).
$$
Every hare-positive word has all its maxima terminal, since the suffix after the first maximum in the input still produces an output ending in the maximum if it contains another copy. For $A,B$ below $m$, the tortoise recurrence gives $T(AmBm)=T(Am)T(B)$, since the first copy must end the left factor.

Here are the block facts used in the proof (Lemma 3 of the manuscript). Overlapping positive intervals have positive union. For positive $XY,YZ$ with $Y$ nonempty, induct on $|Z|$, with the empty case immediate. Let $m=\max(YZ)$. If $Y$ ends at $m$ and $Z$ is nonempty then $Z=m$ for hare, or $Z=Bm$ with $T(B)>0$ for tortoise. Append an empty root slot in the first case or apply the repeated-maximum formula in the second. Otherwise $XY$ lies below $m$ and $Y$ precedes the first $m$ in $YZ$. The part before that first $m$ has a positive decomposition into two slots for one maximum, three for two hare maxima, or two for two tortoise maxima. The slot containing the last letter of $Y$ has form $Y'Z'$ with $Y'$ a nonempty suffix of $Y$ and $Z'$ a prefix of $Z$ shorter than $Z$. By induction $XYZ'$ is positive. Replace that slot by $XYZ'$ and empty the earlier slots.

Thus maximal positive intervals partition each word, and every positive factorization refines them. Adjacent blocks meet at a strict descent. Indeed if a positive left block ends at most as high as the first letter on the right, attach an inverse tree of the left block at the first postorder leaf of an inverse tree of the right block. Use the right child for hare or the left child for tortoise, where equality is allowed. All newly attached labels are at most the old leaf label, so strict ancestor inequalities persist. The root recurrence now certifies positive concatenation.

The hare tree of a positive word has constant leaves $m,mm$. At a nonconstant node $Y m^a$, take as children the $r$ hare blocks $B_i$ of $Y$, where $1\le r\le a+1$. Put $\Delta=a+1-r$ and call the node spare if $\Delta>0$, full otherwise. Put $\Delta=0$ on leaves. Writing $h_i=H(B_i)$, we have
$$
 H(Ym^a)\ge\binom{a+1}{r}\prod_i h_i,
$$
with equality at full nodes by refinement. Thus products of counts on antichains are bounded by the root count. If $\delta$ counts strict ascents minus strict descents, then
$$
 \delta(Ym^a)=\sum_i\delta(B_i)+2-r,\qquad H\ge 2^\delta.
$$
The inequality follows by induction since $\binom{a+1}{r}\ge2^{2-r}$. A unit, meaning a node of count one, has nonpositive balance.

For a tortoise-positive word, terminate at singletons and empty words. Split $AmBm$ into $Am,B$. For a unique maximum $Ym$ with two tortoise blocks of $Y$, split into those blocks. In each split the counts multiply and balances add, including the case $B$ empty. The remaining operation $Ym\mapsto Y$ with $Y$ nonempty and positive is called a lift. It increases balance by one in building the word from the child. Hence the total number of lifts is $\delta$.

Each lift costs a factor at most its node length in the count. For clarity, the series of a positive tortoise word of length $n$ is a polynomial in $z$ with nonnegative coefficients, degree at most $n+1$ and zero constant coefficient. The empty word and singleton give $z,z^2$. At a fresh maximum the series is $z(G_Y^T-T(Y))/u$ by stripping the last maximum from its nonempty factor, allowing trailing empty slots. Thus a lift sends $z^i$ to $z^2+\cdots+z^{i+1}$. At either split the child series multiply. For two blocks this follows since a compulsory cut gives $G_{AB}^T=(u/z)G_A^T G_B^T$ by forbidding trailing empty slots on the left. For $AmBm$, keeping both maxima in one piece contributes $G_{Am}^T T(B)$, separating them contributes $(u/z)G_{Am}^T G_{Bm}^T$, and the sum gives the product. These identities prove the polynomial claim inductively. Evaluating at $z=1$ proves the lift cost because the child degree is at most $n$.

## 2. Locating all lifts

**Interval fact.** A spare hare node $E=w[a:b]$ contains at least $\delta(E)-1$ entire tortoise lift nodes, using half-open intervals. It need not itself be tortoise-positive.

If $a>0$, ascend through hare ancestors until the first strict decrease in left endpoint. Immediately before the child beginning at $a$ there is a sibling block ending at $x=w[a-1]$. If $x<m=\max E$, that whole sibling lies below $m$ and fits in an extra slot before the children of $E$. This would give a positive interval crossing the sibling boundary. Thus $x\ge m$.

A tortoise node starting to the left of $a$ cannot have right endpoint strictly between $a$ and $b$. It contains $x$ but ends below $m$, unless it ends at the first of two terminal copies of $m$ in $E$, when $x>m$ by the multiplicity cap. Choose the smallest tortoise node containing $E$. If it starts left of $a$, it ends at $b$. In fact a longer node would have a child still containing $E$, since splitting inside $E$ violates the endpoint exclusion. Then $x=m$, and the repeated-maximum split leaves $E$ minus its last letter as a child. This child has balance $\delta(E)-1$ since the last step of $E$ is an ascent.

If the smallest node starts at $a$, equality of endpoints gives all $\delta(E)$ lifts. Otherwise minimality forces an interior split. The split cannot be at a repeated maximum, since an interior letter at least $m$ could only be the first of two terminal copies in $E$, and a further copy outside $E$ is impossible. The split therefore occurs at a strict descent. Retain the complete left child and apply the same argument to the smallest descendant containing the remaining suffix of $E$. It begins at the start of that suffix because the right child already does. Every suffix considered still ends at $m$, so the repeated-maximum exclusion persists. This yields a partition into complete tortoise nodes separated by descents. The sum of their balances is at least $\delta(E)$, proving the fact.

**Prime localization.** Follow the unique child of count $p$ at each full node of count $p$ until the first spare $V$. This terminates because leaves have count one. If $V\ne w$, the full root of $w$ has three children since the maximum is doubled. It subtracts one from the sum of balances. All other full nodes on the path add at most zero and their off-path children are units. Thus $\delta(w)\le\delta(V)-1$. By the interval fact **every tortoise lift lies inside $V$**. This conclusion is automatic for $V=w$, and in both cases $\delta(w)\le\delta(V)$. In the rest of the proof only the hare tree below and including $V$ is used. All tortoise lifts are still those of the original word.

## 3. Shift and order estimates

Write $F_A=G_A^H/z$ and $S_d^*(\sum c_j u^j)=\sum_{j\ge0}c_{j+d}u^j$. For constant leaves $F_m=z,F_{mm}=z^2$. For a nonconstant node $A=Ym^a$ put $B=\prod_i F_{B_i}$. Then $G_Y^H=u^{r-1}zB$ by compulsory cuts. Stripping terminal maxima gives
$$
 F_{Ym}=S_1^*(G_Y^H),\qquad F_{Ymm}=S_2^*(G_Y^H)+uzS_1^*(G_Y^H).
$$
For the second identity the two maxima in one factor add two cuts. When separated, stripping the first adds one cut and any $j\ge1$ following slots give $j$ placements for the second, with series $uz^2$ before division by $z$.

In particular $F_A$ has nonnegative coefficients in $u$. At full nodes it is $zB$ or $(1+uz^2)B$ and at spare nodes it dominates $S_\Delta^*(zB)$ coefficientwise. Thus at all nodes $F_A$ dominates both $B$ and $S_\Delta^*(B)$, and inductively
$$
 F_A\succeq z^{(|A|+1)/2}.
$$
Indeed the full prefactors dominate $z$, and $S_\Delta^*(z^c)\succeq z^c$ for $c\ge1$. The exponent $1+\sum_i(|B_i|+1)/2$ is sufficient since $r+1\ge a$. For a spare node the constant coefficient of $S_\Delta^*(zB)$ is at least $1+\sum_i(|B_i|+1)/2>|A|/2$.

For each prime $q$ set $v_q(F)=\min_j(j+\nu_q([u^j]F))$ with $\nu_q(0)=\infty$. Products have order at least the sum of orders, and sums at least the minimum. A shift $S_d^*$ lowers order by at most $d$. Consequently
$$
 v_q(F_A)\ge\sum_i v_q(F_{B_i})-\Delta.
$$
For the extra term at a doubled spare root, $r=1$ gives $uzS_1^*(zB)$ and $r=2$ gives $uz^2B$, both satisfying this inequality. We need no exact multiplicativity. The order is positive precisely when $q\mid H(A)$.

## 4. Two length ranges

Put
$$
 s=\lfloor t^{1/6}\rfloor,\qquad Z=2(s+1)p^{1/(s+1)}.
$$
A node is large if its length exceeds $Z$. A hare node $A$ whose strict ancestors through $V$ have total shift $k\ge s+1$ satisfies
$$
 p=H(V)\ge [u^k]F_A\ge [u^{s+1}]z^{(|A|+1)/2}
 \ge (|A|/(2(s+1)))^{s+1}.
$$
Here one keeps only sibling constant terms in the successive shift bounds and uses monotonicity of the binomial coefficients of $z^c$ for $c\ge1$. Hence a large node has strict ancestor shift at most $s$. Large spare nodes at a fixed such shift form an antichain, each with count greater than $Z/2$, so there are at most $s+1$ of them. The total number $b$ of large spares is $O(s^2)$. If $V$ is small, all lifts cost at most $Z$, and (1) follows at once from $\delta(w)\le t/\log2$ and $\log Z=O(t^{5/6})$. Assume henceforth that $V$ is large.

Starting at $V$, stop on each path at the first unit or first small spare. Write $m_1,m_2$ for the numbers of stopped spares of strict ancestor shift one and at least two, respectively. This exhausts them because $V$ is large and spare. Let $P$ be the product of all stopped spare counts and $U=t-\log P\ge0$. There are $m_1+m_2\le t/\log 2$ stopped spares.

For each large spare $A$, let $d_A$ be its inclusive shift from $V$, so $1\le d_A\le s+2$. Charge each stopped unit to its closest large spare ancestor. If $l_A$ is the total length charged to $A$, then
$$
 p\ge P[u^{d_A}]z^{l_A/2}\ge P(l_A/2)^{d_A}/d_A!,
 \qquad l_A\le 2d_A e^{U/d_A}. \tag{2}
$$
Indeed, descend through full nodes from the children of $A$ until the next spare or unit. Retain $z^{|E|/2}$ at units $E$ and the constant terms of the next spares. Their product of counts is at least the product of stopped spare counts below $A$ by antichain comparison in each subtree. Apply the shifts at $A$ and up through $V$, keeping sibling constants which pay for the other stopped spare counts. This proves (2).

For $i=1,2$, each large spare $A$ with $d_A\ge i$ satisfies
$$
 \log|A|\le U/i+O(t^{5/6}). \tag{3}
$$
Indeed the unit lengths in its subtree sum to at most $2b(s+2)e^{U/i}$, and small stopped spares contribute at most $(m_1+m_2)Z$. In the truncated subtree every unary internal node is a large spare and the number of branching nodes is less than the number of leaves. Each internal node adds at most two letters, and each stopped unit contributes at least one letter. These bounds give (3), in particular for $A=V$ and $i=1$.

The number of large tortoise lifts is at most $b+m_1+m_2$. To see this, use $\delta(w)\le\delta(V)$, expand balances in the truncated tree, and bound internal increments by one per spare and zero per full node. Units contribute nonpositively. Each stopped spare $E$ already accounts for at least $\delta(E)-1$ lifts within its own small interval by Section 2. Subtract these disjoint contributions. For a second count, further truncate at the first large spares with $d_A\ge2$ on each branch. The only remaining small spare stops have shift one. The same subtraction, now including the new stops, shows that at most $2b+m_1$ large lifts lie outside the new stops, where outside means not contained in one of their intervals. This includes the case that $V$ itself is a new stop.

Each large lift costs at most $U/2+O(t^{5/6})$ in logarithms, with an additional $U/2$ allowed for those outside the new stops, by (3) and prime localization. The small lifts cost $O(t^{5/6})$ apiece in logarithms. Since there are at most $t/\log2$ lifts and $bt=O(t^{4/3})$, we conclude
$$
 \log T(w)\le(m_1+m_2/2)U+O(t^{11/6}). \tag{4}
$$

## 5. The primorial cost

Choose one prime from each stopped spare count. Every such prime is smaller than $p$ by the strict factor gain at the spare root $V$. Thus its order at $V$ is zero. Summing the order inequality in the truncated tree bounds its multiplicity by $2b$. Moreover its multiplicity among group one is at most one. Indeed, if that group is nonempty, $\Delta(V)=1$ and all intermediate nodes to those stops are full. Apply the same inequality on just the union of their paths, dropping all other nonnegative orders. This spends only the one shift at $V$.

For any multiset of $m$ primes with multiplicity at most $K$ and any real $y\ge1$, the sum of the logarithms is at least $m\log y-Ky$. The possible deficit is at most $K\sum_{n\le y}\log(y/n)\le Ky$ by integral comparison. With $K=2b$ and $y=\sqrt t$ we get $m_1+m_2=O(t/\log t)$. For
$$
 j=\lceil m_1+m_2/2\rceil
$$
the prime number theorem gives $q_j\le Ct$ for an absolute $C$ if $j\ge1$. Group one pays at least $S(m_1)$. Apply the deficit bound to group two with $y=\sqrt{Ct}$. Including the rounding loss of at most $\log(Ct)$ gives
$$
 \log P\ge S(m_1)+(m_2/2)\log(Ct)-O(t^{5/6})
 \ge S(j)-O(t^{5/6}).
$$
This also holds for $j=0$. Since $U\ge0$, (4) yields (1).

Finally $S(j)\ge j\log t- t/\log t-j\log\log t$ by the same deficit bound with $K=1$ and $y=t/\log t$. Maximizing the resulting quadratic gives $\Psi(t)\le(1/4+o(1))t^2/\log t$. The reverse inequality follows by taking $j=\lfloor t/(2\log t)\rfloor$ and $q_j=O(t)$.

## Audit notes

* The conditional endpoint in the interval argument is essential. If a tortoise node starts to the left of $E$ and ends at its right endpoint, the preceding equal letter and the terminal letter exhaust that maximum, so only the final ascent is lost. The remaining case of a split inside $E$ uses the multiplicity cap again on every remaining suffix.
* The reduction in Proposition 7 of the manuscript, if used, gives the claimed coprimality in [the earlier proof](../round8/upper.md). In its second case $C_1^H(X)>0$ since there are at most two blocks, and $C_2^H(X)>C_1^H(X)$ because every one- or two-piece positive factorization has strictly more placements in three slots. The direct argument here avoids needing the crossing lemma or that reduction.
* Starting directly at $V$ requires the constant coefficient of $F_V$ and the actual shift at $V$. Reusing a first-coefficient bound of size $O(p)$ there would need an extra hypothesis. At a root of shift two the group of shift one is empty. The resulting loss in distinctness is paid for by the half-length exponent in (3).
* The error in (1) is weaker than the $O(t^{7/4})$ of the earlier four-group argument. It suffices for the leading coefficient, and also tends to zero relative to $t^2/(\log t)^A$ for every fixed $A$.
