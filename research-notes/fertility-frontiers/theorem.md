# Random inputs with sparse repetitions have the same exponential fertility moments as permutations

Research note for review. The argument is a proposed paper proof. Its novelty and correctness have not received independent review. No Lean certification is claimed.

## Result

Let $X$ consist of all distinct arrangements of a prescribed multiset of size $N$ on an ordered alphabet. Let $K$ be its largest multiplicity. Choose $S$ to be hare or tortoise, and put $F_S(w)=|S^{-1}(w)|$. For fixed real $q\ge 0$ define
$$
 M_{S,q}(X)=\frac1{|X|}\sum_{w\in X}\phi_q(F_S(w)),
 \qquad
 \phi_q(x)=\begin{cases}x^q&x>0,\\0&x=0.\end{cases}
$$
This averages over all target words. At $q=0$ this is the fraction of attainable targets. At $q=1$ it equals one. At $q=2$ it is the degree of noninvertibility, the expected number of preimages of the output of a uniformly random **input**.

Write $P_q(N)$ for the corresponding moment of ordinary stack sorting on permutations of length $N$.

**Theorem.** For every fixed $q\ge0$ there exists a constant $L_q>0$ such that for every sequence of profiles with $N\to\infty$ and $\log(K+1)=o(\log N)$,
$$
 M_{S,q}(X)^{1/N}\longrightarrow L_q
 = \lim_{N\to\infty}P_q(N)^{1/N}.
$$
In particular, every fixed bound on multiplicities suffices. For fixed $k$ and $n$ distinct letters each used $k$ times, the $n$th roots of the two degrees both tend to $L_2^k$. The $n$th root of their ratio tends to one. This leaves open the sign of the finite-size difference and whether the ratio is unbounded.

Defant and Propp already proved existence of the ordinary permutation limit at $q=2$ in [Theorem 2.5 of the preprint](https://arxiv.org/pdf/2002.07144#page=7), [Theorem 8 of the journal article](https://doi.org/10.37236/9475). The question here is transfer to repeated letters. The two maps originate in [Defant and Kravitz](https://arxiv.org/abs/1809.09158).

## Trees and elementary estimates

A nonempty input is split at the first maximum for hare and the last maximum for tortoise. Recursing gives a plane binary tree with designated left and right slots. The input is its inorder word, the output its postorder word. The labels weakly decrease from parent to child. For hare every left edge is strict, for tortoise every right edge is strict. Conversely these conditions force the designated maximum at every node, so the tree is unique given its inorder input. In particular $F_S(w)$ counts valid shapes labeled in postorder by $w$. There are at most $4^N$ such shapes by the Catalan bound. The average of $F_S$ is one. Hence
$$
 4^{-N}\le M_{S,q}(X)\le 4^{qN},
$$
using $\phi_q(f)\ge 4^{-N} f$ for integer $0\le f\le4^N$.

## Lower bound by large separators

Fix an integer $b\ge1$. Take whole classes of largest symbols, in decreasing order, until their total size $m$ first reaches $N/(b+1)$. Then $N/(b+1)\le m<N/(b+1)+K$. Call this upper multiset $U$ and the remaining lower multiset $V$, of size $l=N-m$. Write $A(U),A(V)$ for the sets of distinct arrangements. Among all arrangements of $U$, a single binary tree shape occurs at least $|A(U)|4^{-m}$ times. Fix this shape, keeping every such arrangement.

The shape has $m+1$ external slots, in bijection with gaps in its inorder word. Prescribe $g=\lfloor l/b\rfloor\le m$ of those slots to have length $b$, one more to have length $l-bg$, and the rest to be empty. Fill each with a lower input. Since all lower labels are strictly smaller than all upper ones, the resulting input tree is exactly the upper tree with the lower trees grafted into those slots. This follows recursively from the choice of maximum. Its postorder emits each slot output consecutively at a position fixed by the shape and slot lengths.

Different choices of upper arrangement and slot output words give distinct targets. Indeed the prescribed positions identify every slot output and the remaining upper postorder labels, which recover the upper arrangement by the fixed shape. Each such target has at least the product of the slot fertilities as its fertility.

To sum this lower bound on moments, draw an arrangement of $V$ uniformly and cut it into the prescribed slot lengths. Conditional on the slot multisets, the slot words are independent uniform arrangements. Let $J$ count length-$b$ slots with a repeated symbol. A union bound gives
$$
 \mathbb E J\le g\binom b2\frac{K-1}{l-1}=O_b(K).
$$
For large $N$ at least half the arrangements have $J\le C_bK$ by Markov's inequality. Each repeat-free full slot contributes moment $P_q(b)$ after rank relabeling. Every other slot of positive length contributes at least $4^{-b}$. Since $P_q(b)\le4^{qb}$, averaging the product gives a lower bound $\tfrac12 P_q(b)^g 4^{-b((1+q)C_bK+1)}$. Finally $|X|=\binom Nm |A(U)| |A(V)|$. Thus
$$
 M_{S,q}(X)\ge
 \frac{4^{-m}}{2\binom Nm}\,P_q(b)^g\,4^{-O_{b,q}(K)}.
$$
Writing $h(t)=-t\log t-(1-t)\log(1-t)$, we obtain
$$
 \liminf\frac{\log M_{S,q}(X)}N
 \ge \frac{\log P_q(b)-\log4}{b+1}-h(1/(b+1)).
$$
This holds for permutations themselves. Taking $b\to\infty$ along a subsequence realizing the limsup of $b^{-1}\log P_q(b)$ proves existence of the permutation limit. The same inequality now gives the desired lower bound for every allowed profile.

## Upper bound by random tie breaking

Draw a target word $W$ uniformly in $X$. Refine each class independently by a uniform permutation of its consecutive ranks. The refined postorder word $\Pi$ is uniform on all $N!$ permutations, since each word has the same number of refinements.

Set $c_q=10(q+3)$ and $t=\lceil c_q N/\log N\rceil$. Call a word bad if any binary shape labeled in postorder by that word has at least $t$ equal-label edges. Even without validity constraints a binary tree has undirected degree at most three, so among those edges a greedy algorithm finds a matching of size $r=\lfloor t/5\rfloor$. Each selected edge removes at most five edges including itself. For any fixed shape and matching, exposing the matched pairs successively gives
$$
 \Pr(\text{all pairs equal})\le (K/(N-2r))^r.
$$
There are at most $4^N 2^N$ possible shapes and edge subsets. Therefore
$$
 \Pr(\text{bad})\le 8^N(K/(N-2r))^r
 \le \exp\{(\log 8-c_q/5+o(1))N\}.
$$
This bound times $4^{qN}$ is $o(4^{-N})$.

For a good word, each valid shape has fewer than $t$ tied edges. On at most $2t$ incident positions in total, require that within each tied label class the refined ranks increase in postorder. Every parent comes after its children, so this makes all tied edges strict. All untied edges remain strict. The probability for each shape is at least $p=K^{-2t}=e^{-o(N)}$, because ordering $a$ positions in one class costs $1/a!\ge K^{-a}$. No simultaneous ordering across shapes is needed.

Let $Z$ be the number of originally valid shapes that survive this refinement. If $F=F_S(W)>0$, then $0\le Z\le F$ and $\mathbb E[Z\mid W]\ge pF$. Consequently $\Pr(Z\ge pF/2\mid W)\ge p/2$. The ordinary permutation fertility of $\Pi$ dominates $Z$. For good words, including $F=0$,
$$
 \mathbb E[\phi_q(F_{\rm perm}(\Pi))\mid W]\ge (p/2)^{q+1}\phi_q(F).
$$
Taking expectations bounds $M_{S,q}(X)$ by $(2/p)^{q+1} P_q(N)+o(4^{-N})$. Together with the elementary moment bounds, this proves the upper limit and completes the argument.

## Scope

The comparison concerns exponential rates at fixed moment order. It does not determine typical entropy, leading constants, the exact permutation growth constant or a pointwise inequality between the two maps. The assumption on $K$ is sufficient. No necessity is claimed.
