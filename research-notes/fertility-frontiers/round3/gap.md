# The first gap above the balance bound

A proposed classification for **arbitrary multiplicities**. Let $H(w)>0$
be the hare preimage count, $C(w)$ the number of inputs mapping to $w$
under both rules, and $\delta$ the number of strict ascents less the number
of strict descents. Write
$$
 \rho(w)=H(w)2^{-\delta(w)} .
$$
The [Lean development](BalanceBound.lean) proves for every prefix $p$
of $w$, including $w$ itself, that $2^{\max(0,\delta(p))}\le H(w)$.
The results below the next heading are further written deductions.

## Theorem

The complete set of ratios strictly below two is
$$
 1,\quad \tfrac54,\quad \tfrac32,\quad \tfrac{25}{16},
 \quad \tfrac74,\quad \tfrac{15}{8},\quad \tfrac{125}{64}.
$$
In this range $C/H$ is either $1$ or $2/3$. In particular every hare
preimage agrees with tortoise whenever $\rho<3/2$. The strict endpoint
matters since $122$ has $H=3,C=2$. If $H$ is prime and $H>5$, then
$H\ge 2^{\delta+1}$.

## Proof by decomposing forced cuts

A forced join of nonempty positive words $A,B$ is $ABm$, with $m$
a fresh maximum and $H(AB)=0$. By [canonical factorization](../round2/overlap-cut.md)
the only possible positive binary cut before $m$ is $A\mid B$.
Its boundary descends. Consequently $H$ and $C$ multiply and balances
add. For the assertion about $C$, any positive common split is also
a positive hare split, and the two children are independent at a single
fresh maximum. The formula holds even if a common count vanishes.

We show that a nonempty word with $\rho<2$ is built by forced joins from
the following words, up to increasing relabeling. In the table $b=N_2$
is the total hare weight over interior binary cuts. A constant word can
have any positive length $s$.

| Component | $H$ | $b$ | $\delta$ | $C$ | $\rho$ |
|---|---:|---:|---:|---:|---:|
| constant | 1 | $s-1$ | 0 | 1 | 1 |
| 12 | 2 | 1 | 1 | 2 | 1 |
| 112 | 3 | 3 | 1 | 3 | $3/2$ |
| 122 | 3 | 3 | 1 | 2 | $3/2$ |
| 123 | 5 | 4 | 2 | 5 | $5/4$ |
| 1234 | 14 | 14 | 3 | 14 | $7/4$ |

Each row follows by the root and binary cut formulas. Induct on length.
Outside the constant case write $w=Um^k$ with $U$ nonempty and strictly
below $m$. If $r$ is the number of canonical blocks of $U$, the
[placement bound](../round2/overlap-cut.md) gives
$$
 \rho(w)\ge\binom{k+1}{r}2^{r-2}.
$$
Thus $r\ge3$ is impossible. When $r=2$ we need $k=1$, a forced join.
Each child has ratio at least one and strictly below two, so induction
applies to both.

Let $r=1$. For $k\ge3$ the placement bound is already two or more.
For $k=2$ and $|U|\ge2$, $b(U)\ge H(U)/2$, so
$$
 H(w)\ge3H(U)+3b(U)\ge\tfrac92 H(U),
 \qquad \rho(w)\ge\tfrac94.
$$
Only the singleton $U$ remains, yielding $122$.

For $k=1$ we have
$$
 H(w)=2H(U)+b(U),\quad
 \rho(w)=\rho(U)\left(1+\frac{b(U)}{2H(U)}\right).
$$
Induction applies to $U$. If $U=ABz$ is a forced join then
$b(U)\ge2H(U)$, because the cut $A\mid Bz$ alone contributes
$H(A)(2H(B)+b(B))$. Thus $U$ must itself be a row of the table.
For constants only lengths one and two survive, giving $12$ and $112$.
An increasing pair or triple extends to the next increasing row.
For either count-three row the new ratio would be $9/4$, and for
$1234$ it would be $21/8$. This completes the classification.

Multiplying the table ratios while staying strictly below two gives
exactly the displayed seven values. All are attained, because relabeling
the entire first factor above the second forces a join. At most one
$122$ can occur. The empty word has ratio one and both counts one.
Finally the only primes among products of the listed hare counts are
three, five and two. This proves the prime assertion.

## Sharp balance examples

For every $d\ge1$ join $d$ increasing pairs, always labeling the first
factor above the second. The result has length $3d-1$, balance $d$ and
hare count $2^d$. No shorter word with this balance and count is possible.
Indeed a ratio-one word uses only constants and increasing pairs, with
exactly $d$ pair leaves in its binary decomposition and at least $d-1$
joins. The sharp examples may be taken to be permutations.

For a double-occurrence target $Xnn$ with three canonical blocks before
the top pair and prime $H>5$, the prime occurs on one block and the other
two have count one. Their balances sum to at most
$\lfloor\log_2 H\rfloor-1$ by the theorem. The two descents and final
ascent therefore give $\delta(Xnn)\le\lfloor\log_2 H\rfloor-2$.
This alone does not exclude every prime diagonal.
