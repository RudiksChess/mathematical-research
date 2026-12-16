# Large prefix counts and distinct branching

**Rudik Rompich · 15 December 2026 · review packet**

The [typical quarter conjecture](../README.md) is open. The proposed obstruction moved from $p^{3/5}$ to $p^{4/5}$, and a new construction crosses that threshold. It is still unknown how frequently this happens with enough distinct offsets. All asymptotic results here are drafts.

The [high-frequency investigation](high/README.md) adds a Lean proof of the finite four-slope inequality, a separate six-slope draft and a [signed sum over three classes of nearby fractions](high/pairs.md) that would suffice for placement. The cancellation needed in that sum remains open.

## The target and what changed

For a word $Y$ with multiplicities at most two, let $H,T$ count preimages under hare and tortoise. Require $H(Y)T(Y)>0$. Write $b=H(Y)$ and let $D,E$ sum products of hare counts over cuts into two and three ordered pieces respectively, allowing empty pieces. For prime $p=D(Y)$ keep each distinct nonzero $a=E(Y)\bmod p$ once, with weight $1/p$. Call this sum through $y$ the quantity $U(y)$. A witness is $V=Yv$ with $v$ a fresh maximum. Its spare tree keeps the vertices where the terminal maximum run has spare capacity, as defined in the [structural note](../structure.md). The [transfer](../transfer.md) and [inverse argument](../../round10/abundance.md) explain the target $U(y)=y^{1-o(1)}$ at every large scale.

| Question | Result to review | Evidence and limits |
|---|---|---|
| Can small moduli supply exponent one? | [Proposed power saving for every witness family with $b\le p^{4/5}$](upper.md), allowing unrestricted branching | [Integer certificate](upper.txt) and [second catalogue enumeration](review_catalogue.txt) agree on 150,349 codes through 512. |
| How different must siblings be? | [A stronger pruning bound](patterns.md) deletes even siblings with different lift modes and ternary counts whenever the finite patterns agree. | [Second moment check](patterns.txt). The earlier path and balance arguments are still required. |
| Did the $0.01265$ proof survive? | [Review and proposed improvement to $0.01298$](review.md) from $U(2y)-U(y)\ge y^{0.05193}$ | [Exact budget](review.txt). No counterexample found. The inherited entropy and analytic estimates remain proof obligations for a referee. |
| Does a large branched witness actually occur? | [A 70-digit prime](prime.txt) with $p^{0.969}<b<p^{0.97}$, 16 leaves above 1,024 and branching depth four | [Direct verification](prime.py) by integer arithmetic and actual word recursion. A simpler witness for the same offset might exist. |
| Can we force the geometry in every witness? | [Minima through 65,536](forks.md) give 78 pairs requiring $b>p^{4/5}$ and a root split with both counts above 64. | Depends on the packing characterization. No prime in the census can reach the two-branch threshold at 1,024. |

For any fixed $r$, assuming the two upper arguments and $U(y)=y^{1-o(1)}$, there must still be $y^{1-o(1)}$ weight after removing all pairs with **either** kind of cheap witness. Every remaining witness has $b>p^{4/5}$ and more than $c_r\log p$ branch vertices of branching depth greater than $r$ after pattern deletion. This is a union bound over two exceptional sets. No coupling of their minimizing representatives is needed.

## A large example that can be checked separately

Take the two seeds of [the construction](five.md#1-preventing-erasure-of-the-constructed-branches). On three successive levels use shift pairs $(4,2),(3,3),(3,2)$. The first new root lifts the two-child product, the second lifts the same product joined also to $12$. Join the last two roots, apply tight padding 90, then append one fresh maximum. The prefix has length 325. The [certificate](prime.py) recursively factors each required prime minus one using the supplied divisors and verifies a unit of full multiplicative order. Trial division closes the small cases. It recomputes $H,T,D,E$ by word recursion, and checks coprime counts and different unlabelled child shapes at all 15 splits of the large tree. No prime distribution assumption enters this example.

## A route around the collision estimate

The [arithmetic projection argument](projections/README.md) turns each prime hit into six offsets in arithmetic progression before removing zero. Adapting Katz and Tao's method gives at least $F(p)^{4/7}-1$ nonzero offsets at a prime with $F(p)$ hits. This bypasses the determinant collision test when aiming for a smaller positive exponent. The [large sieve analysis](projections/sieve.md) removes all reduced denominators with at most three prime factors and two ranges of small numerators from the remaining placement estimate. The high-frequency estimate is open.

## The original two-test route

The [two-factor calculation](arithmetic.md) reaches $b\asymp X^{0.605}$ and isolates pairs with disjoint factors. It is now below the proposed obstruction. The [five-factor construction](five.md) reaches $X^{0.805}$, with branches that survive pattern deletion. The [small arithmetic run](five.txt) gives 704 distinct nonzero prime offsets in 19,868 integer hits using short-word labels. This run has no simultaneous hits from different tuples. Synthetic tests exercise each possible overlap separately.

For a smaller target exponent the [thinning argument](thin.md) leaves just two kinds of pairs, those sharing one prime and those sharing none. The original plan was to control the centered count of simultaneous hits for these pairs and the subcount satisfying the determinant divisibility condition. The first bound would place enough hits on primes. The second would prevent concentration at too few residues. Both remain unproved. Even success at the current input size would supply a small positive exponent for this family.

Existing large-modulus results need care here. For example, [Pascadi's distribution estimate](https://arxiv.org/abs/2505.00653) reaches exponent $5/8$ for primes with triply well-factorable weights. This falls below $0.805$, and here both the residue class and our label weights depend on the tuple. We have no reduction of the two tests to that theorem.

## Reproduction and review scope

From this folder run `bash verify.sh` for fifteen standard-library Python checks, `bash verify.sh --lean` to include the [finite projection proof](high/Projection.lean), or `bash verify.sh --full` to also build the sanitized C++ census through 65,536. The latter checks the old prefix digest as well as the new output. For inherited tests run `bash ../verify.sh --lean` and `bash ../census.sh`. Lean needs the repository's pinned dependencies. The asymptotic estimates remain unformalized. The [uniform prime bound](../../../../formalizations/prime-quarter/PrimeSupply.lean) used in the lower line is instantiated via [an external nonvanishing result](../../../../formalizations/prime-quarter/full/Complete.lean). The regression checks do not independently rebuild that external development.

OpenAI Codex and its agents assisted with arguments, computation and writing. No independent referee report or priority claim is implied.
