# Cutting the prime search to half the prime

The [linear reduction](prime.md) gives an initial bound of $p-5$ on
both searches for a prime $p$. Here are two ways to tighten it. Assume
multiplicities at most two. Write $e(W)=|W|-1+\delta(W)$ for nonempty
words and $b(W)=N_2(W)$ for the interior binary hare cut sum.

**Claim for review.** If a prime diagonal occurs, one of the following holds.

1. There is a nonempty double-occurrence $X$ with $H(Xnn)=T(Xnn)=p$
   for a fresh maximum $n$ and either $3|X|+6\le p$ or $2|X|+8\le p$.
2. There is a nonempty hare-positive $U$ with $D_H(U)=T(U)=p$
   and $2|U|+6\le p$.

The converse follows from the completion in the [linear reduction](prime.md).
Both bounds concern the length of the search variable. The second word
may still require completion to a longer double-occurrence witness.

## A stronger interior-cut estimate

For $H(W)\ge2$,
$$
 b(W)\ge2e(W)-4. \tag{1}
$$
Proceed by induction, using the basic bound $b(B)\ge e(B)$ except for
an increasing pair, where the deficit is one. Write $W=Xm^a$ with $a=1,2$
and $X$ nonempty below $m$. Let $B_i$ be its $r$ canonical blocks,
$h_i=H(B_i)$, $P=\prod_i h_i$. Then
$$
 e(W)=a+1+\sum_i e(B_i),\quad N_r(X)=P,\quad
 N_{r+1}(X)=\sum_i b(B_i)P/h_i.
$$
The formulas for $b(Xm^a)$ in [prime.md](prime.md) give the following cases.

* If $r=a+1$, then $H(W)=P\ge2$ and
  $b(W)\ge(a+1)P+\sum_i b(B_i)P/h_i$.
  With one nonunit child, apply (1) to it and use the basic estimate
  on each unit with multiplier at least two. This gives the result
  since $(a+1)P\ge2(a+1)$. With two or more nonunit children every
  multiplier is at least two. Pay at most two per child for the
  basic estimate's possible deficit. The constant term
  $(a+1)P\ge4(a+1)$ covers this and $2(a+1)$.
* If $a=r=1$, then $b(W)\ge H(X)+2b(X)\ge2e(X)$.
  The possible deficit of two for an increasing pair is covered by
  its hare count two.
* If $a=2$ and $r\le2$, we have
  $b(W)\ge3P+3\sum_i b(B_i)P/h_i$.
  With $s$ increasing-pair children this is at least
  $3\cdot2^s+2\sum_i e(B_i)-2s$, since $b(B_i)\ge0$.
  The constant $3\cdot2^s-2s\ge2$ suffices.

## Tortoise at balance one

If $T(W)>0$ and $\delta(W)=1$, then $T(W)\le|W|$. Induct on length.
Recall that every positive tortoise target has nonnegative balance,
and at zero its count is one.

For a repeated maximum write $W=AmBm$ with $A,B$ below $m$.
The count factors as $T(Am)T(B)$ and the balances add, since for
nonempty $B$ the descent into $B$ cancels the final ascent.
One factor has balance one and the other zero, so induction suffices.
For a single maximum write $W=Vm$. Then $V$ is nonempty of balance
zero. If $T(V)>0$, its count is one, so
$T(W)=D_T(V)=|V|+1$ by the [unit cut series](../TORTOISE.md).
If $T(V)=0$, a positive binary cut exists and consists of two
nonempty blocks. It is the unique such cut by
[canonical factorization](../round2/overlap-cut.md) for tortoise.
Their balances sum to at most one because the boundary contributes
at least minus one before the final ascent. At most one factor needs
the induction hypothesis, and the other has count one.

## Applying the bounds

In the first two cases of the final doubled root in [prime.md](prime.md)
we already have $p\ge |X|+5$. Hence $\delta(Xnn)\ge2$ by the tortoise
estimate. With one block $H(X)\ge2$ and $\delta(X)\ge1$, so
$b(X)\ge|X|$ since $X$ is double-occurrence. Thus $p\ge6+3|X|$.

With two blocks $A,B$, $\delta(A)+\delta(B)=\delta(Xnn)\ge2$, giving
$H(A)H(B)\ge4$ by the balance bound. The weighted refinement
$b(A)H(B)+H(A)b(B)$ is at least $2(e(A)+e(B))-4$.
If only one block is nonunit use (1) on that block, and the basic
bound on the unit. Otherwise each multiplier covers twice the basic
bound with at most two lost per block. Since $e(A)+e(B)\ge|X|$,
adding the three placements gives $p\ge2|X|+8$.

For the reduced middle word $U$, $p\ge |U|+5$ likewise forces
$\delta(U)\ge2$. Thus $H(U)\ge4$ and $e(U)\ge |U|+1$, whence
$p=2H(U)+b(U)\ge2|U|+6$ as claimed.

## Initial finite consequence

For $p\le31$, $X$ need only have length ten or less (it is even),
and $U$ length at most twelve. [The replay script](replay.sh) uses
the joint manuscript's enumerators. The first searches all targets
on at most seven doubled letters ending in the forced maximum pair.
The second searches all normalized words of multiplicities at most two
ending in their maximum through twelve positions, even allowing zero
hare count. Neither search produces a prime equality. Subject to the
written reduction this excludes every prime through 31 at every target
length. The computation alone only excludes the bounded cases.
