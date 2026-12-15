# The eleven row

**Proposition for review.** On double-occurrence targets the row with
$H=11$ consists exactly of $(11,0),(11,1),(11,2)$. In particular the
diagonal pair $(11,11)$ is excluded.

Use [canonical cuts](overlap-cut.md) and the two prefix observations in
[five.md](../five.md). All letters have multiplicity at most two.
Write $b(W)=N_2(W)$ for the weighted sum over **interior** binary cuts,
$H$ for hare fertility, and $\delta$ for ascents minus descents.
A tight word has count one and balance zero. We use
$H\ge2^\delta$ on positive words and $T>1\Rightarrow\delta\ge1$.

## Local accounting

For a nonconstant positive word $W=Um^a$ with maximum $m$ and $a=1,2$,
let $r$ be the number of canonical hare blocks of $U$. They have
descending boundaries, so $\delta(W)=\sum_i\delta_i+2-r$.
If $a=1$, the only possibilities are

* $r=1$, giving $H(W)=2H(U)+b(U)$,
* $r=2$, giving $H(W)=H(A)H(B)$ for the two blocks $A,B$.

In both cases
$$
 b(W)=H(U)+2b(U)+N_3(U).
$$
Indeed $b(W)=C_2(U)-C_1(U)$ in the notation of the canonical-cut note,
with $C_j(U)=\sum_i\binom{j+1}i N_i(U)$. In particular for $r=2$,
$$
 b(W)=2H(W)+b(A)H(B)+H(A)b(B). \tag{1}
$$
For $a=2$ the counts at $r=1,2,3$ are respectively
$$
 3H(U)+3b(U)+N_3(U),\quad
 3H(A)H(B)+b(A)H(B)+H(A)b(B),\quad H(A)H(B)H(C).
$$
At $r=3$, cutting off $A$ gives $b(W)\ge3H(W)$ from the
two-block placement in $BCmm$.

The following list is useful. Every nonempty positive word of length
at least two has $b\ge1$ and indeed $b\ge H/2$ by the canonical-cut note.

1. For a tight word, $b=0,1,2$ occur only at lengths $1,2,3$ respectively.
   Constants give the singleton and equal pair. Otherwise only the single
   maximum with two tight blocks is possible, as three unit blocks at a
   doubled maximum give negative balance. Apply (1). Equality at two
   requires both blocks to be singletons.
2. At count two, $b=1$ forces a strictly increasing pair, even without
   a balance assumption. Indeed a single maximum over a positive $U$
   needs $H(U)=1,b(U)=0$. Two blocks give $b\ge4$, and a doubled
   maximum requires three blocks. At balance one the three-block case
   is impossible. Thus every other count-two word of balance one has
   two blocks below a single maximum, a count-two block $P$ of balance
   one and a tight block $L$, in either order, with
   $b=4+b(P)+2b(L)$.
3. At count three and balance one, $b=3$ or $b\ge6$.
   For a single maximum over one block, that block must be tight with
   $b=1$, hence an equal pair, giving $b(W)=3$. Two blocks give at
   least six by (1). A doubled maximum over one block requires a singleton,
   giving $b(W)=3$ by the two direct cuts. Two unit blocks have insufficient
   balance, as do three blocks of product three.
4. At count four and balance one, $b\ge4$. A single maximum over a positive
   block requires $H(U)=1,b(U)=2$ (count two with $b=0$ is impossible),
   giving $b(W)\ge5$. Two blocks under a single maximum or three under
   a double give the asserted estimate directly. At a doubled maximum
   one block cannot give four, and two blocks must both be units, of
   insufficient balance.

## High words

Call a word high here if its count is eleven and its balance is at least
two. We show that the balance is exactly two and the possibilities are

* a core $ABmn$ where one of $A,B$ is a strictly increasing pair,
  the other an equal pair, $H(AB)=0$ and $m,n$ successive fresh maxima,
* a wrapper $Q L m$ or $L Q m$ with $Q$ high, $L$ tight and the
  concatenation before $m$ of zero hare count.

Induct on length. At a doubled maximum with one block, $H(U)\le2$
by $b(U)\ge H(U)/2$. To have balance at least two requires $H(U)=2$.
Now $b(U)\le1$ forces an increasing pair, yielding nine. With two blocks
the product is at most three, giving total balance at most one.
With three blocks the counts are eleven, one, one by primality. Their
balances sum to at most three by $H\ge2^\delta$, and to reach three
the count-eleven block must itself be high, thus of balance two by
induction, a contradiction.

A single maximum over two blocks likewise forces a shorter high word
and a tight block by induction. Over one block, $2\le H(U)\le4$ and
$\delta(U)\ge1$. For count four the required $b(U)=3$ is impossible
by item 4 if the balance is one. If it is two, the only possible shape
is a single maximum over two blocks, giving $b\ge8$ by (1). Indeed
one block would require $H=1$ by the count-four calculation, and a
doubled maximum has balance at most one by the strengthened balance
bound (a singleton below it gives count three).
Count three requires $b(U)=5$, excluded by item 3. Count two needs
$b(U)=7$. Item 2 now gives $b(P)+2b(L)=3$, forcing $b(P)=b(L)=1$,
exactly the core described above. This finishes the induction.

## The doubled root

Suppose $H(Xnn)=11$ and $T(Xnn)>1$ with $X$ of even length below $n$.
Thus $\delta(Xnn)\ge1$. At one block $H(X)\le2$. Count two forces
the increasing pair as before. Count one forces $X$ tight with $b(X)\le2$,
hence of length at most three. The only even possibility is an equal
pair, giving six.

At two blocks the product is two or three by balance and the coefficient
three. One block $P$ has that product as its count and balance one, the
other $L$ is tight. For three we need $b(P)+3b(L)=2$, excluded by
item 3. For two we need $b(P)+2b(L)=5$. If $b(P)=1$, the lengths
are two and three. Otherwise $b(P)=5,b(L)=0$ by item 2. Equation (1)
then forces the inner blocks of $P$ to be an increasing pair and a
singleton, giving lengths four and one. Both totals are odd.

At three blocks we therefore have a high word and two tight words.
The total balance is one. We explain why the crossing argument in
[five.md](../five.md) applies unchanged. A core $Q=ABmn$ has no proper
prefix of balance two, since the boundary of the pairs descends and
their balances are one and zero. The maximum of $A$ strictly exceeds
that of $B$, since otherwise a lower first pair could be placed before
the second pair's maximum by a positive split, or the shared maximum
would occur at least three times. Thus $T(AB)=0$, and the unique positive
interior tortoise cut is between the pairs. Indeed cutting inside $A$
leaves a suffix ending below its maximum and cutting inside $B$ leaves
a prefix ending below its maximum. Hence $T(ABm)=2$.

If $F$ is tight and $H(FQ)=0$, its maximum is at least $n$,
since otherwise $F\mid ABm$ is a positive cut before $n$. For $W=F$
or $W=PF$ with a descent into $F$, positive $T(WQ)$ forces $W$ to
end in $n$ (any larger letter makes the count zero). The separated
maximum rule gives $T(WQ)=T(W)T(ABm)=2T(W)$, at most two for $F$,
and zero for $PF$ by the tight-prefix observation.

These are precisely the base cases needed in the crossing argument.
For clarity, all high words have prefixes of balance at most two,
and a proper prefix of balance two can only arise by stripping wrappers
with the high child first. This follows inductively from the descending
boundaries, tight-prefix bound and the core prefix check. The two wrapper
steps in the section “An obstruction to crossing a tight block” of
[five.md](../five.md) use only these prefix properties, zero hare count
before the final maximum, and the preceding two crossing bounds. They
therefore prove the same crossing bounds here. In particular, as in
its final split, a high first block violates the tortoise prefix bound,
a high middle block forces the cut before the last tight block, and a
high last block permits only the cut after the first tight block.
In the latter two cases the count is at most two.

## Attainment

The targets 121325544366, 211325443566 and 523114532466 give respectively
$(11,0),(11,1),(11,2)$. The companion program evaluates every binary
inverse cut for each target. The upper bound is a written argument,
independent of finite enumeration and pending external review.
