# Simultaneous prescription at every stack capacity

Research draft for Rudik Rompich. OpenAI Codex developed the argument and computational checks. Pending independent review and a priority search.

The [compiled draft](../research-notes/simultaneous/main.pdf) gives an additional linear threshold in Sections 22–25. The software here implements the earlier direct construction. See [independent integer checks](uniform_audit.py) and [their transcript](uniform_audit.txt) for the word-level completion.

## Statement

Use the stack maps with capacity $a$ from [Khan](https://arxiv.org/abs/2609.05681). A smaller input letter is pushed. For a larger letter pop the top and retry. Equal letters may be pushed until the top run has length $a$, when one copy is popped before retrying. Drain the stack at the end. Write $F_a(W)$ for the number of preimages of $W$ at capacity $a$. Put $F_a(\varnothing)=1$, and define
$$
 G_a(W)=\sum_{j\ge0}u^j\sum_{W=W_0\cdots W_j}\prod_{i=0}^j F_a(W_i).
$$
All pieces are consecutive and may be empty. A jet of order $k$ is the truncation through $u^k$. A word is $b$-uniform on $N$ letters if it has $b$ copies of each label in $\{1,\ldots,N\}$. On these words $a=1,b$ give the [tortoise and hare](https://arxiv.org/abs/1809.09158), and larger capacities behave like $b$.

**Theorem.** Fix $b\ge2$, $m\ge2$ and $k\ge0$. For every sufficiently large $N$, every element of
$$
 \left((\mathbb Z/m\mathbb Z)[u]/(u^{k+1})\right)^b
$$
occurs as $(G_1(W),\ldots,G_b(W))$ for a single $b$-uniform word on $N$ letters. All $b$ exact integer fertilities may be required positive.

In particular, already at three copies, one may fix the two endpoint jets and vary the entire middle jet arbitrarily modulo any integer. This differs from the [exact middle-count result](middle-power.md), where the endpoint counts are fixed over the integers. The conclusion here imposes no primality or size control on the exact counts.

## 1. Common operations

Write $\delta f=(f-f(0))/u$ and $z=(1-u)^{-1}$. All series computations may use a finite precision chosen backwards from the desired output. Appending one fresh maximum applies $L=z\delta$ in every capacity. If the last letter of $A$ exceeds all of $B$ then no positive piece crosses the boundary in $AB$, since every output ends in its maximum. Consequently $G_a(AB)=uG_a(A)G_a(B)/z$, by cutting at that boundary and accounting for empty pieces. Appending a fresh largest letter to $AB$ gives the product in every channel. Denote this join by $J(A,B)$. Disjoint alphabets are sufficient when arranged in decreasing blocks. Overlap is allowed under the stated boundary condition.

A singleton and an equal pair have series $z^2,z^3$ in every capacity. Thus the diagonal construction of [Sections 1 and 2](universal.md#1-operations) applies without change. We will use the following consequences.

1. We can multiply all channels by any prescribed jet with constant one. This uses only singletons, pairs, products and single lifts, on distinct alphabets.
2. We can apply $\delta$ itself by lifting and multiplying by $z^{-1}$.
3. At any fixed precision we can prescribe the weight $w=|W|+1$ modulo any even integer, and independently the parity of the number $D$ of pair labels introduced by these operations. Use identity factors after the other constructions. The one label in the seed below with multiplicity $b$ is always counted separately, even when $b=2$.

Here and below when a factor with constant one is specified, the one is a residue. All actual integer counts in these constructions are positive, as joins multiply them and a single lift allows cuts with an empty slot.

## 2. An integral basis from one word

Take $E=12^b$ (the letter 1 followed by $b$ copies of 2). Let $X=uz=z-1$. A nonempty-cut polynomial assigns power $X^{j-1}$ to a product over $j$ nonempty pieces. Its conversion to the weak series multiplies by $z^2$, by inserting empty slots. For the initial piece $12^i$ with $i\ge1$ there are $1+\min(a,i)$ preimages, corresponding to the positions of 1 among the first $\min(a,i)$ maxima or just after them. The other pieces are runs of 2 with one preimage each. Thus
$$
 G_1(E)=z^{b+1}(z+1),\qquad
 G_a(E)-G_{a-1}(E)=z^{b-a+2}\quad (2\le a\le b).
$$
Indeed the extra choice appears for initial run lengths $i\ge a$ and the sum of the remaining cut weights is $1+\sum_{i=a}^{b-1} X z^{b-i-1}=z^{b-a}$. The first formula also counts the case of the first piece equal to 1.

Multiply the seed vector by $z^{-b-2}$ and apply $\delta$. Call the result $\mathbf W$. Before the shift the first row and successive differences are
$$
 2-u,\ (1-u)^2,\ (1-u)^3,\ldots,(1-u)^b .
$$
After the shift these polynomials have degrees $0,1,\ldots,b-1$ and leading coefficients $\pm1$. Therefore the columns $\mathbf W,\delta\mathbf W,\ldots,\delta^{b-1}\mathbf W$ evaluated at zero have determinant $\pm1$. The same columns form a basis over every truncated residue ring. For this statement we can work with the ideal polynomial vector, realizing it to whatever finite precision is required.

## 3. Using the basis with only scalar multiplication and shifts

Write $\mathbf W_i=\delta^i\mathbf W$. We claim we can realize
$$
 \sum_{i=0}^r A_i\mathbf W_i,\qquad A_r(0)=1,
$$
for $0\le r<b$. At $r=0$ use a diagonal product. For $r>0$ put $B_i=A_i/A_r$. By induction realize
$$
 \mathbf W_{r-1}+u\sum_{i=0}^{r-1}B_i\mathbf W_i .
$$
Its highest multiplier has constant one. Applying $\delta$ gives $\mathbf W_r+\sum_{i<r} B_i\mathbf W_i$. Multiply by $A_r$ to finish. Only one copy of the seed is used.

For an arbitrary target $\mathbf Q$, expand $\mathbf W_{b-1}(0)+u\mathbf Q$ in the basis. Its highest multiplier has constant one by evaluation at zero. Realize this vector and apply $\delta$ once more. The word $U$ obtained has one label of multiplicity $b$, some $A$ singleton labels and $D$ other labels of multiplicity two. No label exceeds multiplicity $b$.

## 4. The triangular effect of a run

Let $x$ be a fresh maximum and append $x^r$. Write $g_i=[u^i]G_a(U)$, $c=\min(a,r)$. Then the new coefficient of degree $i$ is
$$
 \sum_{j=0}^i \sum_{d=1}^r B(r-d,i-j)\,g_{j+\min(a,d)},
 \quad
 B(s,t)=
 \begin{cases}
 \binom{s+t-1}{s}&t>0,\\
 [s=0]&t=0.
 \end{cases}                                                     \tag{1}
$$
In a weak cut the first $x$ lies in slot $j+1$ and shares that slot with $d$ maxima in total. An output piece $R x^d$ with $R$ below $x$ has preimages indexed by $\min(a,d)+1$ consecutive input blocks separated by maxima. Before capacity is reached, every maximum flushes the preceding block. Once a maximum is emitted no smaller output can follow, so after the first excess maximum all further blocks must be empty. This proves the weak-cut term. The remaining pure runs are distributed among the other slots in $B(r-d,i-j)$ ways.

Only $j=i,d=r$ reaches $g_{i+c}$ and its coefficient is one. The map is therefore onto at every finite precision, including over composite moduli. Choose the first $c$ input coefficients freely and solve successively for the rest. The same operation preserves positive integer counts by the preimage description.

## 5. Completing the multiplicities

Fix $K=3b-4$. Require $(b-1)A+(b-2)D+K$ odd. Make $b-1$ lists, the first $b-2$ containing all $A+D$ labels, the last containing just the $A$ singleton labels. Enhance each list with one new high label if its length is even and two if it is odd. Each resulting list has odd size. Use distinct high labels for these enhancements, plus $b-2$ further labels to join the lists. This uses at most $K$ high labels. The number left over is even by the parity requirement, since the total length of the $b-1$ odd lists plus the $b-2$ joins is odd. Put all extra labels into the first list.

Append to $U$ increasing runs of these $K$ high labels, each repeated $b-1$ times. Call the result $B$ and its largest letter $x$. Separately make each enhanced list into a tight permutation on its labels, meaning a recursive product of singletons under $J$. On $s$ odd labels this has series $z^{s+1}$ and ends in its largest letter. Join the resulting permutations from the left into $C$, using the reserved $b-2$ labels as increasing new maxima above every list. The enhancement labels of earlier lists are higher than those of later lists. This makes the first join valid even with shared labels, and subsequent joins have a larger last letter still. Thus $C$ is tight, ends in $x$, and $C$ with its final letter removed has zero fertility in every capacity because its final join has a forced cut. For $b=2$ there is just one list, which we take of length at least three.

Now put $V=BCy^b$ with $y$ a fresh largest letter. Every label occurs exactly $b$ times. No positive piece crosses $B|C$. Indeed it would have to end in the last $x$ of $C$, containing an earlier $x$ separated from this last one. At capacity at least two, an output with at least two maxima must end in at least two consecutive maxima, by the drain. At capacity one, split a putative preimage at its last input $x$. The left output contains all earlier maxima and must end at the final $x$ of $B$, and the right output would be $C$ without its final letter. This is impossible by the forced cut just noted.

Consequently $G_a(BC)=u z^{|C|}G_a(B)$. The final run $y^b$ gives by (1) an output of degree $i$ with leading input coefficient $[u^{i+a-1}]G_a(B)$ of multiplier one, followed by terms of smaller input indices. The integer fertility is positive since the full pieces $B,C$ can occupy separate slots. It follows that **once $K$ and the series $z^{|C|}$ are fixed**, we can solve backwards, first for the vector on $B$ and then for the vector on $U$ using (1) for its $K$ runs. The required precision on $U$ is at most $k+b-1+K(b-1)$. Use Section 3 to attain that vector.

## 6. Fixing the sizes without circularity

Take $P$ an even multiple of the period $P_m(k+b-1+K(b-1))$ of the [diagonal construction](universal.md#1-operations). Plan for $|C|+1\equiv0\bmod P$, hence $z^{|C|}=z^{-1}$ to the needed precision. This fixes the backwards problem in Section 5, independently of the actual multiplicities in $U$.

Write $S=N-K-2$ for the intended $A+D$. Then $|C|=(b-1)S-D+K$. Choose
$$
 D_*\equiv (b-1)S+K+1\pmod P,\qquad w_*\equiv S+D_*+b+1\pmod P .
$$
Use the adjustment of Section 1 to arrange $D_0\equiv D_*\bmod2$ and $w(U_0)\equiv w_*\bmod P$. For the provisional word let $S_0=A_0+D_0=w(U_0)-D_0-b-1$. Put $d$ equal to the least nonnegative residue of $D_*-D_0$ modulo $P$ and $t=S-S_0+d$. Then $d$ is even, $P\mid t$ and for $S-S_0\ge2P+4$ we have $t\ge3d+4$. Join $U_0$ with a tight word of weight $t$ made of $d$ pair leaves and $(t-3d)/2$ singleton leaves.

This adds $t-2d$ singletons and $d$ doubles, preserves the jets, and gives exactly $S$ labels besides the seed's full label in $U$. The new $D\equiv D_*\bmod P$ forces $|C|+1\equiv0\bmod P$ as planned. In particular $|C|$ is odd and the extra labels can be distributed as required. There are now enough singletons even for the one-list case. For fixed $b,m,k$ there are finitely many target vectors and residues of $N$ modulo $P$. A maximum threshold over these cases suffices. $\square$

**Size bound.** For fixed $b,m$, the threshold may be taken $O_{b,m}((1+k)^{1+\omega(m)+\omega(m)^2})$ by [the same estimate](universal.md#6-quantitative-consequences). The number of scalar jets, runs and lifts outside the diagonal subroutines is bounded in terms of $b$, and every shift costs only one extra input degree.

**Number of witnesses.** Every fiber contains at least $(N!)^b/C_{b,m,k}^N$ words for large $N$. Choose independently the tight permutation in the large singleton-leaf padding and the $b-1$ enhanced permutations in Section 5. Each has $N-O_{b,m,k}(1)$ labels, and the [balanced split count](universal.md#6-quantitative-consequences) applies. The label sets and the lengths of these blocks stay fixed, so different choices give distinct words. The logarithm of each fiber size is therefore $bN\log N+O_{b,m,k}(N)$, by comparison with all $(bN)!/(b!)^N$ words.

## Checks

[The construction program](uniform.py) uses the diagonal operations of [universal.py](universal.py). See [the transcript](uniform.txt) for which checks expand actual words and which evaluate compressed plans. They provide regression tests, with the general claim resting on the written argument.
