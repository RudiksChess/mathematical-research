# One comparison for all moments and for typical fertility

Proposed strengthening of [the elementary moment proof](theorem.md) and
[the log-fertility argument](typical.md). Only the ordinary permutation
limit from the former and the permutation recurrence from the latter are
needed here. Neither step assumes this transfer result.

**Theorem candidate.** If the largest multiplicity $K$ in a multiset of
size $N$ is $o(N)$, both hare and tortoise have the permutation exponential
rate $L_q$ at every fixed real moment order $q\ge0$, including support
at zero. Both also have the permutation limit $h$ in probability and in
$L^1$ for log fertility per input position. All statements are for one
pass. The comparison is uniform along any such sequence of profiles.

## A sparse coupling of output permutations

Use the random ranks from Step 2 of [typical.md](typical.md). In particular
the input $P$ is uniform on all $N!$ permutations. Collapse its consecutive
rank classes to obtain $X$. The two permutations to compare are

- $V$, ranks read in the postorder of the word tree built from $X$,
- $Z$, ranks read in the postorder of the permutation tree built from $P$.

If $c(v)$ means collapse then $N!\Pr(V=v)=F_S(c(v))$ and
$N!\Pr(Z=v)=F_s(v)$. Both marginal multiplicities are bounded by $4^N$.
Mark positions as in [typical.md](typical.md), keeping the marks attached
to occurrences. The unmarked ranks agree in relative postorder by the
maximum-gap induction there.

Let $B$ be the number of marked positions. In the word tree, every mark
is incident to a parent-child edge whose two labels coincide. Indeed the
lowest common ancestor of two equal positions with no larger intervening
letter is a maximum on their inorder interval, hence has that same label.
The paths to both positions have constant label by monotonicity. The
converse follows from the inorder interval of a subtree.

Given one postorder and $B=b$, the number of possibilities for the other
is at most
$$
 D_b=\binom Nb^2 2^{12b}.
$$
Choose the marked positions in each postorder. In each tree discard subtrees
devoid of marks and suppress every unmarked node with only one surviving child,
keeping left and right slots at each remaining node. The relative inorder
and postorder of all marks are preserved. The resulting skeleton has $b$
marked nodes and at most $b-1$ unmarked branching nodes when $b>0$.
Preorder with three bits per node (mark and child-presence flags) determines
each skeleton by recursive parsing. The two skeletons recover the common
marked inorder from the source and convert it to the destination postorder.
Interleave with the unchanged unmarked subsequence. The empty case has one
choice. This bound holds in **both** directions.

## Large deviations for marks

Use natural logarithms here. Fix a large constant $A$ and put
$t=\lceil A N/\log(N/K)\rceil=o(N)$. Outside the event $B\le2t$,
the word tree has at least $t$ tied edges and hence a matching of size
$r=\lfloor t/5\rfloor$, since selection of any edge removes at most five.
Take a union bound over all shapes and edge subsets. For a fixed matching
the constrained positions are in **inorder**, so exposing the random input
pair by pair bounds their coincidence probability. This does not condition
on a particular shape being valid. We obtain
$$
 \Pr(B>2t)\le8^N\left(\frac K{N-2r}\right)^r
 \le \exp((\log 8-A/5+o(1))N).
$$
In particular the exponential decay rate can be made arbitrarily large.
The good joint support has maximum degree at most
$D=\sum_{b\le 2t}D_b=\exp(o(N))$ by the binomial entropy bound.

## Comparing powers, including zero

Count good input permutations leading to each pair $(v,z)$ in an integer
matrix. Its row and column sums are the restricted marginal multiplicities.
For a line with $d\le D$ positive entries and $q>0$ the ratio of the
$q$th power of its sum to the sum of $q$th powers lies between
$\min(1,d^{q-1})$ and $\max(1,d^{q-1})$ by concavity or convexity.
For $q=0$ the ratio is $1/d$ with the support convention. Zero lines
contribute nothing. Thus the row and column moments differ by at most a
factor $D^{|q-1|}$ in either direction.

Normalize sums by $N!$. The full row moment is exactly $M_{S,q}(X)$ in the
notation of [theorem.md](theorem.md) because every word has the same number
of refinements. The full column moment is $P_q(N)$. Either restricted moment
is at least $(1-\Pr(B>2t))4^{-N}$. The deleted marginal alone has moment
at most $\Pr(B>2t)4^{N\max(q-1,0)}$ by integrality and the Catalan bound.
Choose $A$ so this last expression is $o(4^{-N})$. Combining good and deleted
parts costs at most the constant $\max(1,2^{q-1})$ times the sum of their
moments, also for support. Taking $N$th roots proves the claim.

## Typical log fertility

Take $A$ so the bad probability decays exponentially. The conditional
entropy of either postorder given the other is bounded in bits by
$1+\log_2 D+\Pr(B>2t)\log_2(N!)=o(N)$, by also describing the event flag.
The self-information comparison from [typical.md](typical.md) finishes
the proof. This step does not require control of derivatives in $q$.

## Boundary of this result

For the single-letter multiset $K=N$, every moment is one and the typical
log fertility is zero. The sparse hypothesis cannot simply be dropped.
The common-input statistic needs its own lower bound. See
[overlap.md](overlap.md) for an example where that statistic behaves
differently even when $K=o(N)$.
