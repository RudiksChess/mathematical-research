# Every sufficiently large middle fertility occurs at the fixed endpoints $(1,9)$

Research draft for Rudik Rompich. OpenAI Codex developed the argument and the accompanying computations. Independent checking and priority review remain open.

Write $F_m(w)$ for the number of inputs with output $w$ under [Khan's stack map of capacity $m$](https://arxiv.org/abs/2609.05681). Push a smaller input and pop a smaller top before retrying a larger input. On equality, push unless the top run already has length $m$, in which case pop and retry. Drain at the end. On words with each letter appearing three times we write $T=F_1$, $M=F_2$, $H=F_3$. The endpoints are the [Defant–Kravitz tortoise and hare](https://arxiv.org/abs/1809.09158). Call these words **3-uniform**.

**Theorem 1.** For every odd $K\ge15$, some family of 3-uniform words on $K$ letters has $T=1$, $H=9$ and realizes every integer in
$$
 [9,K-5]
$$
as a middle fertility $M$. Throughout that family even the full cut records at both endpoints coincide. Consequently the single endpoint pair $(1,9)$ permits every integer $M\ge9$ when the alphabet size can vary.

**Theorem 2.** Fix an integer $s\ge0$. For every sufficiently large odd $K$, a family on $K$ letters with common endpoint cut records, $T=1$ and $H=3^{s+2}$ realizes at least
$$
 K^{s+1-o(1)}
$$
distinct positive middle fertilities, as $K\to\infty$ with $s$ fixed.

This answers the fixed-power question in the project's [capacity note](https://github.com/RudiksChess/mathematical-research/blob/98243d08f8810cf117454ef845d8fecd2bc875b8/literature/capacity-fibers.md). At infinitely many different $h$, the middle spectrum at $(1,h)$ is infinite. For each such $h$ and any prescribed finite target number of values, a single common alphabet and common complete endpoint records suffice. The common records can change when $K$ changes.

## 1. Two operations on cut polynomials

For a nonempty word $W$ let $C_m(W)$ have coefficient at $z^i$ equal to the sum of products of $F_m$ over cuts into $i+1$ nonempty consecutive pieces. Set $F_m(\varnothing)=1$. Write $u=1+z$. We use **order** at zero, the least exponent with nonzero coefficient.

Every nonempty positive output ends with its largest letter, since a copy remains on the stack until the drain. If the fresh maximum $x$ occurs $a$ times, the count for $Bx^a$ equals the sum over cuts of $B$ into $1+\min(a,m)$ possibly empty consecutive slots of the products of their counts. Indeed each input maximum flushes the preceding smaller block. After the first overflow an emitted maximum cannot be followed by smaller letters, so subsequent input gaps must be empty. This describes the input uniquely. In particular, when $a\le m$ all copies of a maximum must occur together at the end of any positive output, and when $a>m$ the last $m$ symbols must be maxima.

Say $U|V$ is **forced** if every piece in $UV$ crossing that boundary has zero count at all three capacities. This holds if the last letter of $U$ exceeds every letter of $V$. For $a\in\{1,2,3\}$ set $J_a(U,V)=UVx^a$ with a forced boundary and a fresh largest $x$. At a given capacity put $R=C_m(U)C_m(V)$ and $R_i=[z^i]R$. Then
$$
 C_m(J_a)=\sum_{i=1}^a E_{a-i}
 \left[z^2(1+z^{-1})^{1+\min(i,m)}R\right]_{\ge0},
 \qquad E_0=1,\quad E_j=zu^{j-1}\quad(j>0). \tag{1}
$$
Brackets discard negative powers. Indeed $C_m(UV)=zR$. Condition on the first cut piece containing $x$ having $i$ copies of it. With $b$ earlier pieces and $\ell$ nonempty slots in this piece there are $b+\ell$ pieces of $UV$, weighted by $\binom{1+\min(i,m)}{\ell}$. The power through that first piece containing $x$ is $b$, giving (1). Cuts of the remaining maxima contribute $E_{a-i}$.

The following cases suffice.
* At capacity one, $C_1(J_a)=u^{a+1}R$. At every capacity $C_m(J_1)=u^2R$.
* At capacities two and three, $C_m(J_2)=(u^2(1+z+z^2)R-R_0)/z$, with constant $3R_0+R_1$.
* At capacity two, $M(J_3)=3R_0+R_1$. At capacity three, $H(J_3)=6R_0+4R_1+R_2$.

Our second operation is $Q(A)=xAx$, for nonempty $A$ and fresh largest $x$. It satisfies
$$
 C_1(Q(A))=u^2 C_1(A),\qquad
 C_m(Q(A))=u^2 C_m(A)-F_m(A)\quad(m=2,3). \tag{2}
$$
For a cut with at least two parts the first $x$ must stand alone, since a piece starting at that $x$ cannot end within $A$. The contribution is $zC_m(Ax)=u^2 C_m(A)-F_m(A)$ by the slot formula for one maximum. Explicitly, $b$ earlier pieces and $\ell$ nonempty slots contribute $\binom2\ell [z^{b+\ell-1}]C_m(A)$ at degree $b$ of $C_m(Ax)$, with negative indices zero. The uncut word has count zero for $m=2,3$. For $m=1$ it has count $T(A)$, as splitting the input at its last maximum forces the earlier output block to be $x$ and the later block to be $A$. In general that split is a cut of the output minus the last maximum into two parts with all earlier maxima in the first part. This proves (2).

## 2. A movable block

Let $Y=2122$ and $G=3+3z+z^2$. Then
$$
 C_1(Y)=C_2(Y)=u^3,\qquad C_3(Y)=zG.
$$
Indeed the uncut word has counts $(1,1,0)$. The first two come respectively from the inputs $2212$ and $2221$, forced by the occurrence of $1$ between emitted maxima. The three two-piece cuts have total weight $3$ at each capacity (at capacity one the cuts $2|122$ and $212|2$ contribute $2$ and $1$, while at capacities two and three only $2|122$ contributes, with weight $3$). The three three-piece cuts have total weight $3$ as $12$ contributes $2$, $22$ contributes $1$, and $21$ contributes zero.

Build $B_{n,j}$ from $(n+1)/2$ leaves using single joins, where $n$ is positive odd and $0\le j\le\min(2,(n+1)/2)$. Take $j$ leaves equal to $Y$ and the other leaves singletons. At each join use disjoint alphabets with all left labels above the right ones, relabeling each child in order. There are $n$ singleton labels, $j$ private triples and
$$
 C_1(B_{n,j})=C_2(B_{n,j})=u^{n-1+3j},
 \qquad C_3(B_{n,j})=u^{n-1}(zG)^j.
$$
In particular $B_{n,0}$ is a permutation ending at its maximum, available on any specified set of $n$ labels.

For positive odd $n,k$ and $j=1$ or $2$ with $n\ge2j-1$, set
$$
 A=J_1(Q(B_{n,j}),B_{k,2-j}).
$$
At capacity three the argument of $Q$ already has zero constant. Therefore
$$
 C_3(A)=u^{n+k+2}z^2G^2,\qquad
 C_2(A)=u^{k+1+3(2-j)}(u^{n+1+3j}-1).
$$
Thus $C_3(A)$ has order two with leading coefficient $9$, independent of where the two copies of $Y$ lie. The middle polynomial has order one with leading coefficient $n+1+3j$. This is the freedom we need. The tortoise polynomial is $u^{|A|-1}$.

For Theorem 2 use $s$ more blocks with positive odd parameters $t_i$. For each $t=t_i$ set $D_t=J_2(B_{t,1},\text{singleton})$. Direct substitution in (1) gives
$$
 C_1(D_t)=u^{|D_t|-1},\quad M(D_t)=t+5,\quad
 C_3(D_t)=u^{t+1}(1+z+z^2)G.
$$
There are $t+1$ singleton labels, one double and one triple. Starting at $A$, successively adjoin each $D_{t_i}$ by a single join on descending disjoint alphabets. Denote the resulting word by $A'$. For $s=0$, take $A'=A$. It has
$$
 L=n+k+1+\sum_i(t_i+2)
$$
singletons, $1+s$ doubles and $2+s$ triples. Its hare polynomial depends only on $s,L$, has order two and leading coefficient $3^{s+2}$. The middle polynomial has order one and leading coefficient $(n+1+3j)\prod_i(t_i+5)$.

## 3. Completing the alphabet without changing the two leading coefficients

Put $d=2s+5$. Apply $Q$ repeatedly to $A'$ until there are $d$ doubles, obtaining $P$. There are at least two such applications. By (2) these multiply the middle and hare polynomials by powers of $u^2$ and preserve both orders and leading coefficients. The tortoise polynomial remains $u^{|P|-1}$.

Let $S$ be the set of $L$ singleton labels and $a_1<\cdots<a_d=x$ the double labels in $P$. In particular $a_{d-1},x$ exceed every singleton. Partition $a_1,\ldots,a_{d-1}$ into two sets $E_1,E_2$, putting the smallest two labels into $E_2$ if $L$ is odd, and only the smallest if $L$ is even. All remaining labels go into $E_1$. Both $S\cup E_i$ have odd size. Form permutations $R_i$ of type $B_{|S\cup E_i|,0}$ on these two sets, and let
$$
 R=R_1R_2x,\qquad V=PRbbb
$$
for a fresh largest $b$. The last letter of $R_1$ is $a_{d-1}$, greater than all labels of $R_2$. Thus $R$ is a single join with cut polynomial $u^{|R|-1}$ at every capacity.

**The equal-maximum boundary $P|R$ is forced.** A positive crossing piece must end at the final $x$ of $R$, since $P$ ends at $x$ and the interior of $R$ has smaller letters. At capacities two and three the ending run of a repeated maximum must have length at least two, which fails. At capacity one split the piece minus its last $x$ at the last input maximum as in (2). The first part contains the preceding $x$ and so must end at that $x$, the last letter of $P$. The second part would be $R_1R_2$, which ends below its maximum. This proves the assertion for all crossing pieces, including ones containing both copies of $x$ in $P$.

Every singleton of $P$ occurs in both permutations, every double appears once more in $R$, and the private triples are untouched. Hence $V$ is 3-uniform on
$$
 K=L+d+s+3=n+k+\sum_i t_i+5s+9
$$
letters. Relabel by ranks. We have $V=J_3(P,R)$, so (1) yields
$$
 \boxed{T(V)=1,\quad H(V)=3^{s+2},\quad M(V)=(n+1+3j)\prod_i(t_i+5).} \tag{3}
$$
For fixed $s,K$, the entire endpoint polynomials agree, since $L$ is then fixed and (1) uses only the endpoint polynomials of $P,R$. In particular $C_1(V)=u^{3K-1}$.

## 4. Counting values

For $s=0$, take $n+k=K-9$. At $j=1$ the odd $n$ from $1$ to $K-10$ give all odd values from $5$ through $K-6$. At $j=2$ the odd $n$ from $3$ to $K-10$ give all even values from $10$ through $K-3$. Their union contains the asserted interval. This proves Theorem 1.

For fixed $s$ use $j=1$. Choose the $s+1$ odd positive numbers $n,t_1,\ldots,t_s$ independently up to $K/(2(s+1))$. For sufficiently large odd $K$, equation (3) and the size formula allow the remaining parameter $k=K-5s-9-n-\sum_i t_i$, which is positive and odd. The number of choices is $\gg_s K^{s+1}$. Each product in (3) is at most $(K+5)^{s+1}$. It determines its parameters up to at most $\tau(M)^{s+1}$ possibilities, since each factor divides $M$. Here $\tau(a)$ is the divisor count. For any $\delta>0$ one has $\tau(a)\ll_\delta a^\delta$ by multiplying $e+1\le p^{\delta e}$ for $p\ge2^{1/\delta}$ and bounding $(e+1)/p^{\delta e}$ uniformly in $e$ at each smaller prime. Thus the largest multiplicity is $K^{o(1)}$, proving Theorem 2. $\square$

## Reproduction and scope

Run **python3 -B middle_power.py | diff -u middle_power.txt -** beside this note. The program uses the forward rule, a separate inverse recurrence, and polynomial identities to test small cases. The proofs above require no numerical extrapolation. These are existence statements. They give neither the smallest possible fixed hare endpoint with infinite spectrum nor the best growth rate in the alphabet size.
