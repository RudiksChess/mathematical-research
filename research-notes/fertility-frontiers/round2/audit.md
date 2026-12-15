# Internal proof audit and a quantitative transfer estimate

These checks concern the mathematical arguments in the first packet. They are
an internal second reading with separate computational tests. The proofs
remain subject to external review.

## The coupling

In [transfer.md](../transfer.md), the refinement of any fixed input word
places its ranks uniformly within each class. The word tree is already fixed,
so its postorder acts by a fixed permutation on these ranks. The resulting
output is uniform among the refinements of that output word, regardless of
which preimage produced it. This verifies the normalization by $N!$ for
both marginals, even if one output has many word preimages.

The compression step must preserve the order of the marks in **both**
traversals. Pruning an unmarked subtree deletes nothing marked. Contracting
a unary unmarked node replaces its subtree by the surviving child on the same
side of its parent. In either traversal this leaves the surviving marks in
the same order. With $b$ marks, each remaining unmarked node branches,
so at most $2b-1$ nodes remain when $b>0$. There is one empty encoding for
$b=0$. The two encodings, each with at most three bits per retained node,
suffice because the marks have the same inorder in both trees.
[check_skeleton.py](check_skeleton.py) actually decodes in each direction
from the source postorder, two index sets and two flag streams. It separately
checks the tied-edge characterization against the interval definition.
The [table](skeleton.txt) includes empty, fully tied, distinct and mixed inputs.

For the exceptional event one must fix a tree shape and matching **before**
the random labels are exposed. A shape fixes the inorder positions, and
conditional on earlier pairs matching the chance of each next equality
is at most $K/(N-2r)$ for a matching of size $r$. This is a union bound
over unconditional events. Conditioning on the true tree shape instead
would change the distribution. In the power comparison the ratio of a
line moment to its entrywise moment lies in one common interval for rows
and columns. Its endpoint ratio is $D^{|q-1|}$, including $D$ for support.
Integer entries ensure that a deleted unit of mass adds at most one new
support point. The choice of large-deviation constant can depend on the
fixed moment order. No conclusion uniform over unbounded $q$ follows.

## Quantitative version for typical fertility

Use bits for entropy. Let $B$ count marked positions, $\mu=\mathbb E B$,
and $h_2$ be binary entropy in bits. Conditioning on $B$ and using the two
skeletons gives, in either direction,
$$
 H(V\mid Z)\le \log_2(N+1)+2N h_2(\mu/N)+12\mu .
$$
Indeed average $2\log_2\binom NB+12B$ and use concavity. The pair count
in [typical.md](../typical.md) yields the more explicit bound
$$
 \mu\le 2K+4K\ln(N/K).
$$
Classes with fewer than $K$ larger occurrences together have size below
$2K$. For a later class of size $r$ with $t\ge K$ larger occurrences,
its contribution is at most $2Kr/t\le4K\ln((t+r)/t)$. The logarithms
telescope. Since $h_2(x)\le x\log_2(e/x)$ and the latter is increasing
up to one, the self-information comparison gives, for $1\le K\le N$,
$$
 \frac{\mathbb E |\log_2 F_S(S(X))-\log_2 F_s(s(P))|}{N}
 = O\!\left(\frac K N (1+\ln(N/K))^2\right).
$$
Here $P$ is the random refinement, $s$ the ordinary permutation map and
$S$ either word map. Use $\mu\le N$ when the displayed bound on $\mu$
is larger. The $\log(N+1)/N$ term is absorbed since
$\ln(N+1)\le\ln(2K)+\ln(N/K)$. This gives the typical comparison for
$K=o(N)$ without a tail estimate. It bounds the cost of changing models,
leaving the permutation concentration estimate separate.

## Agreement

The marked gaps in [agreement.md](../agreement.md) are different from
the preceding marked positions. Only a later copy with no intervening
larger letter forbids the gap immediately after it. Removing the smallest
class cannot invalidate an allowed gap of a larger class, and reinsertion
into free gaps recovers a unique history. In the recurrence the diagonal
term avoids $r$ gaps, while a gain of $h$ extra marks uses $k-h$ gaps.
The first possible step with at least $k$ free gaps is $d$ for fixed $k$.
Starting the majorant later, when $F_j\ge 2k$, avoids small denominators.
The majorant is entire, which also controls derivatives on each fixed
disk in [the correction proof](correction.md). Its constants depend on $k$.
The growing-multiplicity analysis uses separate finite bounds.

[check_templates.py](check_templates.py) places distinct negative markers in
the free gaps of each upper input to find the exact output intervals. It
reconstructs the entire common-count table using the binary recurrence
in each interval and compares it with direct two-stack simulation for
**every split** of each [listed profile](templates.txt). This checks
overlap between contributions as well as support. The independent
[profile test](profile.py) additionally bounds how many templates can
contribute to a single output, on all profiles through seven positions.
Tests on finitely many inputs cannot validate the limiting estimates or
establish priority.
