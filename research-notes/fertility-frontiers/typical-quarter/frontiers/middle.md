# Recovering an entire intermediate-capacity record from one fertility

**Research proof draft · 19 December 2026 · for Rudik Rompich, developed with OpenAI Codex**

Use [Khan's capacity operators, Definition 2.1](https://arxiv.org/pdf/2609.05681#page=3) and the [seed table and notation](../../../../literature/capacity-fibers.md). Every word in our final families has each letter exactly three times, so $F_1=T$ and $F_3=H$.

**Proposed theorem.** For infinitely many $h$ there is a positive integer $t$ such that
$$
 \#\{F_2(W)>0:(T(W),H(W))=(t,h)\}
 \ge \exp\!\left(c(\log h\,\log\log h)^{1/3}\right)
$$
for an absolute $c>0$. Both endpoint cut records are fixed throughout each family. Here $t$ can vary with $h$. For the stronger restriction $t=1$ we separately get $\gg(\log h)^2$ distinct positive middle counts along an unbounded sequence.

The main point is a conversion from **records** to **scalar values** by appending one common sequence of words. It is expensive in length, leaving the power bound $h^\epsilon$ open.

## 1. The polynomial join

Write $U(z)=\sum_{j\ge1}P_2(U)_j z^{j-1}$ for the middle record of a word, using the same symbol for word and polynomial in formulas. Put $u_i=[z^i]U(z)$. For a join $UVx^a$ assume $x$ is fresh and largest and the last letter of $U$ exceeds every letter of $V$. Shared letters elsewhere are allowed. No positive piece can cross the boundary in $UV$ because every output ends in a largest letter. Its record is $zUV$.

Group the partitions after adjoining $x^a$ by the first piece that contains $x$. If it contains $i$ copies, the prefix inside this piece splits into $\min(i,2)+1$ possibly empty slots. Indeed the first two copies, if present, can be pushed while a third causes an emission. After this first emission all remaining inputs must be maxima. Thus for $R=UV$ the contribution up through this piece is the polynomial part of
$$
 (1+1/z)^{\min(i,2)+1} z^2 R .
$$
The extra $z$ compared to the record of the prefix counts the new piece when no slot is occupied. Equivalently, if $s$ pieces precede it and $\ell$ slots are occupied, take the coefficient for $s+\ell$ nonempty pieces of $UV$, multiplied by the number of choices of slots. These terms carry $z^s$. The remaining $a-i$ maxima contribute $1$ if zero, otherwise $z(1+z)^{a-i-1}$. This gives independently the transform in the seed note. The same calculation at each endpoint replaces 2 by its capacity, so joins preserve agreement of full endpoint records.

Summing these expressions gives the following middle polynomials with $R_0=u_0v_0$.
$$
 \begin{array}{ll}
 a=1 & (1+z)^2 R,\\
 a=2 & ((1+z)^3+z^2(1+z)^2)R/z-R_0/z,\\
 a=3 & T_V(U)=(MUV-(1+z)R_0)/z,\quad M=(1+z)^3(1+z+z^2).
 \end{array} \tag{2}
$$
In particular all joins of positive children give positive values. For the triple join the constant term is $3u_0v_0+u_1v_0+u_0v_1$. All three formulas have nonnegative matrix entries as functions of one child with the other fixed.

## 2. Exponentially many records and a quadratic chain

Start with $111$ on a fresh alphabet. In each of $r$ steps apply $T_A$ or $T_B$ for the two 9-letter seeds from the table. Relabel onto descending disjoint alphabets before each step, and always use a fresh triple root. Every result is 3-uniform of length $n=12r+3$. Both endpoint records are fixed. The tortoise value stays one since a triple join has exactly one forced two-piece split under tortoise.

The $2^r$ middle polynomials are distinct. At a primitive cube root $\omega$ the table gives $A(\omega)=0$ and $B(\omega)=\omega$. The initial polynomial $(1+z)^2$ is nonzero at $\omega$, and every triple join is nonzero there by (2) and positivity. Equality $T_V(U)=T_{V'}(U')$ implies $M(UV-U'V')=(1+z)(u_0v_0-u'_0v'_0)$. Degree forces both sides to vanish. Evaluating $UV=U'V'$ at $\omega$ recovers which seed was used last, and cancellation recovers the previous polynomial. Induction proves the assertion.

For a scalar bound with $T=1$, a swap from $BA$ to $AB$ in chronological order strictly increases the middle count. In fact
$$
 T_B(T_A(U))-T_A(T_B(U))=u_0 C(z)
$$
where the ascending coefficients of $C$ are
$$
 (310,1486,4004,7632,10867,11879,10078,6623,3322,1233,320,52,4).
$$
Substitution in (2) cancels the term containing the whole polynomial $U$ and the terms involving $u_1$. Every later join preserves coefficientwise increase and strict increase of the constant. Starting from $B^{\lfloor r/2\rfloor}A^{\lceil r/2\rceil}$ and successively swapping gives $\lfloor r^2/4\rfloor+1$ distinct values. The common hare value lies between $18^r$ and $4^n$ by the seed note. This proves the assertion for $t=1$.

## 3. A 3-uniform word with prescribed modular behavior

Choose the primes $\mathcal P$ congruent to 1 modulo 4 in $(n,10n]$. The prime number theorem for the fixed modulus 4 gives
$$
 \sum_{p\in\mathcal P}\log p\sim 9n/2,\qquad
 \#\mathcal P\ll n/\log n .
$$
Thus for sufficiently large $n$, $\prod_{p\in\mathcal P}p>8^n$. We build a single 3-uniform probe $V$ of length $O(n^2/\log n)$ with
$$
 p\mid v_0,\qquad p\nmid v_1\quad(p\in\mathcal P). \tag{3}
$$

**Permutation pieces.** For each prime $p=5+4j$, start at $12$ and do $j$ single-root joins with singleton right children. By (2) the polynomial is $(2+z)(1+z)^{2j}$. Append a single fresh maximum to this permutation. If $D,E$ are the counts for two and three weak slots before appending, then the new fertility is $D$ and the new two-weak-slot count is $D+E$, by placing the new maximum in the first or second slot. We have $D=5+4j=p$, $E=9+12j+4j^2\equiv 1/4\bmod p$. Hence the new linear coefficient $D+E-2D$ is a unit modulo $p$. This uses only permutations, so all capacities agree here.

Join the resulting permutations using single fresh roots. Their constant terms multiply to the squarefree product of the chosen primes. Reduction of the linear term at $p$ leaves only the derivative on the unique $p$ factor, a unit. The resulting permutation has length $L=O(n^2/\log n)$. It can be padded to any length at least $L+2$ preserving (3), by joins with a singleton or a copy of $12$, adding two or three letters and multiplying the constant by one or two.

**Filling all copies.** Take $N=2(L+2)$. Use the following permutations, with independent order-preserving relabelings of suitable padded pieces.

* $P_1$ uses $1,\dots,N+1$ and ends in $N+1$.
* $P_2$ uses $1,\dots,N$.
* $P_3$ uses the upper half of $1,\dots,N$ and $P_4$ the lower half.

All pieces end in their respective maxima by construction. Put $a=N+1$, $b=N+2$, $c=N+3$, and form
$$
 U=P_1P_2 bbb,\qquad W=P_3P_4 aa,\qquad V=UWccc .
$$
Each join has the required boundary. Each low letter occurs twice in $U$ and once in $W$. The label $a$ occurs once in $U$ and twice in $W$, completing the multiplicities. All three fertilities are positive by the forced cut between positive children. For either the double or triple join of two pieces satisfying (3), their product $R$ modulo $p$ has its first nonzero coefficient at degree two. By (2) the output has first nonzero coefficient at degree one, proving (3) at every stage. This construction uses shared alphabets only across boundaries where a positive crossing is impossible.

## 4. Reading all coefficients with one scalar

Apply $T_V$ exactly $n$ times to each polynomial from §2, relabeling with fresh disjoint alphabets at each step. The words remain 3-uniform. Both endpoint records remain common by (2) and its endpoint versions.

Suppose two initial polynomials differ, with first differing coefficient at index $i\le n-1$ and difference $\Delta_i$. For any piece of length $l$, its fertility is at most $4^l$: a legal stack run has $l$ pushes and $l$ pops, and the output together with their pattern determines each pushed letter by matching pops. There are at most $2^{n-1}$ partitions. Thus $0<|\Delta_i|<8^n$, and some prime $p\in\mathcal P$ does not divide $\Delta_i$.

In the linear operator $T_V$ a coefficient can move down by at most one index per application, at cost exactly $v_0$. Staying at an index costs $v_1$ modulo $p$ by (2), including at index zero. For $e=\nu_p(v_0)\ge1$, expand the final constant difference as a sum over paths of $n$ steps. All paths beginning above $i$, or beginning at $i$ and ever moving up, contain at least $i+1$ downward steps. They vanish modulo $p^{ei+1}$. Exactly $\binom ni$ paths start at $i$ and use just downward and stationary steps ending at zero. Hence the difference is congruent to
$$
 \Delta_i\binom ni v_0^i v_1^{n-i}\pmod{p^{ei+1}} .
$$
Its valuation is exactly $ei$ since $p>n$. This proves simultaneous separation of all $2^r$ scalar middle counts by the same construction.

The final length is $O(n^3/\log n)$, so $\log h\ll n^3/\log n$. The endpoint hare count grows at least as $18^r$ by the forced joins. We obtain $(\log h\,\log\log h)^{1/3}\ll n\ll r$, proving the claimed bound. $\square$

**What remains.** To obtain $h^\epsilon$ by this approach one would need much cheaper separation or a direct argument for the unpadded comb. The [finite checks](middle.py) support the identities, with no claim of Lean verification, priority or external review.
