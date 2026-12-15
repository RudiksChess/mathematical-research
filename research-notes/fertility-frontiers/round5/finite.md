# Finite prime rows and cofinite composite rows

Write $H,T$ for hare and tortoise fertility. Put
$$
 \mathcal J_h=\{T(w): H(w)=h,\ w\text{ is a nonempty double-occurrence word}\}.
$$
Let $\delta$ be the number of strict ascents minus strict descents. Throughout the proof, every word has multiplicities at most two unless specified otherwise.

**Theorem.** For every prime $p$, the row $\mathcal J_p$ is finite. Every $t\in\mathcal J_p$ satisfies
$$
 t\le 2^{(\log_2(2p))^2/4}.
 \tag{1}
$$
More precisely, for $t>1$ and $\lambda=\log_2(2p)$,
$$
 \log_2 t\le \tfrac14(\lambda-\log_2\lambda+O(1))^2
 \qquad (p\to\infty).
 \tag{2}
$$
For each composite $h=rs$ with $r,s\ge2$, the row contains every integer $t\ge r+4$ by [`Joint.composite_row`](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/Joint.lean). Thus among $h\ge2$ the prime rows are exactly the finite ones. The row at one is contained in $\{0,1\}$ by the unit bound from [the prime reduction](../round3/prime.md).

## 1. The reduction preserves the second count

Suppose $H(w)=p$ is prime and $T(w)=t>1$. The needed cases of [the prime reduction](../round3/prime.md) are the following.

* **Middle.** There exists a nonempty $U$ with $H(U)>0$, $D_H(U)=p$ and $T(U)=t$, where $D_H$ sums over weak binary cuts.
* **Root.** There exists a nonempty double-occurrence $X$ with at most two canonical hare blocks and a fresh maximum $m$ such that $H(Xmm)=p$ and $T(Xmm)=t$.

Here is why the three-block argument works with an arbitrary second count. Write $w=Xmm$. The hare rule allows at most three [canonical blocks](../round2/overlap-cut.md) in $X$. With three, exactly one block has hare count $p$ and the others have hare count one. Call them a prime block and units, respectively. Each unit has tortoise count zero or one.

In the crossing argument of the prime reduction, prefix exclusion does not use the desired tortoise value. Strengthen its simultaneous reduction assertion to the following. If $F$ is a unit, $Q$ a prime block, $H(FQ)=0$ and $T(FQ)=t>1$, there is a middle word with this same $t$. In the spare-slot case from that argument, the only surviving possibility has $Q=Ym$ with $H(Y)>0$ and $D_H(Y)=p$. The factorization is $T(FQ)=T(F)T(Y)$, so $T(F)=1$ and $T(Y)=t$. In the full-slot case the same exclusion of cuts leaves only the products $T(FS)T(L)$ or $T(F)T(GS)$, where $S$ is the shorter prime child, and $L,G$ are units. The factor outside the shorter crossing must equal one, so induction retains $t$. This verifies the strengthened assertion including its recursive step. At the final three-block root, prime block first is impossible, and the orders unit–prime–unit and unit–unit–prime give the very same two products by the forced tortoise cuts. This proves the two alternatives.

Conversely the root is itself a witness. Each middle word can be relabeled increasingly to use positive labels and completed by [`Joint.realize_middle`](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/Joint/Reduction.lean) without changing the pair $(D_H(U),T(U))$.

## 2. A sharp bound on tortoise counts at fixed length and balance

Let $W$ have $T(W)>0$ and length $n\ge1$. Write $G_W$ for its tortoise weak-cut series in the variable $u$, and $z=(1-u)^{-1}$. The following bound holds with $d=\delta(W)$:
$$
 0\le d\le n-1,\qquad
 T(W)\le \binom{n+d}{d}-\binom{n+d}{d-1}
 =\frac{n-d+1}{n+d+1}\binom{n+d+1}{d}.
 \tag{3}
$$
A binomial coefficient with negative bottom index is zero. The maximum in (3) is attained for every $n,d$ in range under the multiplicity cap two.

Define a linear operator on polynomials in $z$ by
$$
 \mathcal L z^i=z^2+z^3+\cdots+z^{i+1}\quad(i\ge1),\qquad \mathcal L1=0.
$$
In terms of $u$, this is $P\mapsto z(P(z)-P(1))/u$. Thus it represents a fresh maximum added to a positive word. The [tortoise cut formulas](../TORTOISE.md) give a decomposition into two types of steps.

1. For a repeated maximum $W=AvBv$, $G_W=G_{Av}G_B$, also for $B$ empty. The two factors are positive, their lengths sum to $n-1$, and their balances add to $d$. We set $G_{\varnothing}=z$ and $\delta(\varnothing)=0$.
2. For a unique maximum $W=Yv$ with $Y$ nonempty, a positive $Y$ gives $G_W=\mathcal L G_Y$, increasing balance by one. Otherwise the root cut requires two nonempty positive factors $Y=AB$. Each is a canonical block, since a positive interval crossing their boundary would merge with both by [overlap closure](../round2/overlap-cut.md). Thus $G_Y=(u/z)G_AG_B$ and $G_W=G_AG_B$. The boundary descends by [the tortoise concatenation argument](../round4/balance-three.md), so the balances add to $d$.

Starting with $z$ and $z^2$ for the empty word and singleton, this proves nonnegativity of balance and expresses $G_W$ as a polynomial with nonnegative coefficients in $z$ of degree $n+1$. Each product multiplies tortoise counts at $z=1$. Each lift multiplies the previous count by at most the previous degree, so by induction $T(W)\le n^d$.

For the sharper inequality compare coefficients **in $z$**. For polynomials $P,Q$ with nonnegative coefficients,
$$
 (\mathcal LP)Q\preceq \mathcal L(PQ),
$$
as seen on monomials. Moving all lifts above products therefore yields
$$
 G_W\preceq \mathcal L^d z^{n-d+1}.
$$
Indeed each lift increases the degree and balance by one, while products add both. Evaluating the right side at $z=1$ gives (3). To check the formula, let $A(d,r)=(\mathcal L^d z^r)(1)$. Then $A(0,r)=1$ and $A(d,r)=\sum_{i=2}^{r+1}A(d-1,i)$. The binomial difference $\binom{r+2d-1}{d}-\binom{r+2d-1}{d-1}$ satisfies this recurrence by summing Pascal's identity. Finally a [tight word](../round4/unified.md) of length $n-d\ge1$ with cut series $z^{n-d+1}$ followed by $d$ successive fresh maxima attains the bound.

## 3. Length versus the prime first count

Let $W$ be $U$ in the middle case or $Xmm$ in the root case. In both cases $n=|W|$ denotes the **full reduced length**, and $d=\delta(W)\ge1$ by (3) and $t>1$. We claim
$$
 p\ge 2^{d-1}n. \tag{4}
$$
Use just the interior-cut inequality (1) of [the search note](../round4/search.md), before the special assumptions on the diagonal there.

* For the middle case $p\ge2^d(n+1-d/2)$, which implies (4) since $d\le n-1$.
* For two blocks of $X$, $p\ge2^d(n-1-d/2)$, which suffices since $d=\delta(X)+1\le n-2$.
* For one block of $X$, $p\ge3\cdot2^{d-1}(n-2-(d-1)/2)$. Again $d\le n-2$, and $3(n-2-(d-1)/2)\ge3(n-1)/2\ge n$ since $n\ge4$.

This proves (4), so $n\le p$. In particular all values above one on the prime row can be enumerated by the two finite tests on rank-normalized reduced words with $n\le p$.

Combining (4) with $t\le n^d$ gives
$$
 \log_2 t\le d(\lambda-d)\le\lambda^2/4,
$$
proving (1). For (2), use $t\le\binom{n+d}{d}\le(2en/d)^d$ from (3). If $d\ge\lambda/4$, then
$$
 \log_2 t\le d(\lambda-\log_2\lambda+\log_2(8e)-d)
 \le \tfrac14(\lambda-\log_2\lambda+\log_2(8e))^2.
$$
For $d<\lambda/4$ the earlier bound is at most $3\lambda^2/16$, which is smaller for all sufficiently large $\lambda$. This finishes the proof.

The bound and dichotomy are written mathematical arguments. The earlier Lean certificates cover individual ingredients and the separate progression theorem.

## 4. The first new small row

The unreduced inequalities in Section 3 are increasing in integer
$d\ge1$ up to the indicated limits. Thus $p\ge2n+1$ for the middle
case, $p\ge2n-3$ for two blocks and $p\ge3(n-2)$ for one block.
At $p\le17$ the middle length is at most eight and the full root length
is at most ten, even. The [forward check](check_finite.py) therefore
covers all required inputs. It runs both stacks over all ordered profiles
through length eight with multiplicities at most two, then over all
113,400 double-occurrence inputs of length ten. For the middle cases
it recovers $D_H$ by splitting the word and looking up both normalized
parts in the forward histograms. It also checks (3) with equality
attained for each balance through length eight.

The [results](finite.tsv) for $p=17$ give precisely $2,4,6,8,9$ among
values above one. In particular $2113243455$ realizes $(17,9)$ and
comes from the length-ten search. Together with the [Lean witnesses](Row17.lean)
for all seven inclusions, the proposed exact row is
$$
 \mathcal J_{17}=\{0,1,2,4,6,8,9\}.
$$
The exclusions depend on the written reduction and the enumeration.
The [generator](row17.py) produces the seven Lean proofs without
assuming these exclusions. See also [the growth of finite rows](heights.md).
