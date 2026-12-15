# A sharper search bound and the primes through 43

We refine [the half-prime estimate](half.md). No new classification of
individual prime rows is needed. The arguments remain subject to review.

## The interior cut bound at count three and above

With multiplicities at most two, $e(W)=|W|-1+\delta(W)$, and $b=N_2$,
we claim
$$
 H(W)\ge3 \quad\Longrightarrow\quad b(W)\ge3e(W)-8. \tag{2}
$$
For every positive nonempty word we have $b\ge e-1$, with $b\ge e$
except at an increasing pair. At count at least two we additionally
have $b\ge2e-4$, so $2b\ge3e-5$ for each nonunit positive word.

Use induction on length, writing $W=Xm^a$ as in [the first reduction](prime.md),
with $r$ canonical blocks $B_i$ of $X$, counts $h_i$ and product $P$.
Thus $e(W)=a+1+\sum e(B_i)$.

**Full slots.** Suppose $r=a+1$, so $P=H(W)\ge3$. Here
$$
 b(W)\ge (a+1)P+\sum_i b(B_i)P/h_i .
$$
If there is exactly one nonunit block, apply (2) to it. Each unit
has multiplier $P\ge3$ and $b\ge e$, giving (2). With exactly two
nonunit blocks, each has multiplier at least two, hence costs at most
five in deficit relative to $3e$. Units still cost nothing.
Since $P\ge4$, the excess $(a+1)(P-3)\ge2$ absorbs two of the ten.
With three nonunit blocks, all multipliers are at least four, so the
total deficit is at most nine by $b\ge e-1$ and nonnegativity.
Here $P\ge8$ more than covers the remaining unit.

**Doubled maximum with an empty slot available.** If $a=2,r\le2$,
then $b(W)\ge3P+3\sum b(B_i)$ by the coefficient formulas.
For $s$ increasing-pair blocks, $3P-3s\ge3(2^s-s)\ge3$.
Thus $b(W)\ge3\sum e(B_i)+3$, which suffices.

**Single maximum with one block.** Here $H(X)>0$ and
$b(W)=H(X)+2b(X)+N_3(X)$. The singleton $X$ would give $H(W)=2$,
and an increasing pair gives $W$ an increasing triple with
$b(W)=4=3e(W)-8$. Otherwise $b(X)\ge e(X)$.
Remove the first letter of $X$ to obtain a nonempty positive suffix $V$,
using the initial deletion lemma of the joint manuscript.
Every interior cut of $V$ becomes a ternary cut of $X$ by splitting
off the first letter. Hence
$$
 N_3(X)\ge b(V)\ge e(V)-1\ge e(X)-3,
$$
because the first letter accounts for at most one ascent and one unit
of length. Thus $b(W)\ge1+2e(X)+e(X)-3=3e(W)-8$.

## Consequence for prime diagonals

Let $p$ be prime. By [the reduction](prime.md) and the
[balance-one argument](half.md), a witness implies at least one of
the following two tests succeeds.

**Doubled prefix.** Search $X$ of even length with $p\ge3|X|+4$ and
$H(Xnn)=T(Xnn)=p$. Indeed, in the one-block case the previous bound
$p\ge 3|X|+6$ suffices. For two blocks $A,B$, the sum of their balances
is at least two, so $H(A)H(B)\ge4$ and $e(A)+e(B)\ge|X|$.
If one is a unit, the other has count at least four. Apply (2) to it
and $b\ge e$ with multiplier at least four to the unit. Adding the
three placements gives $p\ge12+3|X|-8$. If both are nonunits,
two counts of two would give an even count at least twelve.
Otherwise the product is at least six. Each refinement multiplier
is at least two, so $2b\ge3e-5$ gives $p\ge18+3|X|-10$.

**Middle word.** Search $U$ of multiplicities at most two with
$H(U)>0$, $D_H(U)=T(U)=p$ and $p\ge3|U|+5$.
We already have $\delta(U)\ge2$. The possibility $H(U)=4$ would
give balance exactly two, hence ratio one in the [gap theorem](gap.md).
Such a word has only constant and increasing-pair leaves in its forced
decomposition, with exactly two increasing pairs. For a forced join,
$D_H/H=2+b/H$ adds across the two children by the unique-cut formula.
Each constant contributes an integer and each increasing pair contributes
$5/2$. Thus $D_H(U)$ is divisible by four, impossible. Consequently
$H(U)\ge5$ and $p=2H(U)+b(U)\ge10+3(|U|+1)-8$.

For $p\le43$ the first test needs $|X|\le13$, therefore at most twelve
by parity, and the second needs $|U|\le12$. The first search covers
the [seven alphabet sizes](diagonal-seven.txt) through seven doubled
letters, including the final pair. The second covers
[1,806,336,383 normalized candidates](middle-twelve.txt) ending in
a maximum through length twelve. The second search even allows
$H(U)=0$. Both searches return no prime equality.

The [replay](replay.sh) is exhaustive for those bounds. **Conditional
on the written reduction, no prime through 43 occurs on the diagonal
at any length.** This does not resolve the conjecture for all primes.
The next prime, 47, allows $|X|=14$ and $|U|=14$. The latter exceeds
the range of the current middle-word replay.
