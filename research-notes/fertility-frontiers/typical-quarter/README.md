# The typical quarter conjecture

**Rudik Rompich · 15 December 2026 · working notes for independent review**

Let $H(W)$ and $T(W)$ count distinct inputs mapping to $W$ under hare and tortoise respectively. The alphabet may vary. Let $\mathcal J_p$ list distinct $T(W)$ for targets with $H(W)=p$ in which each letter present occurs exactly twice. Set $M(p)=\max\mathcal J_p$ and $R(p)=(\log p)^2/\log\log p$.

**Goal.** Show or refute that for every $\varepsilon>0$ the proportion of primes through $X$ satisfying both
$$
 \left|\frac{\log|\mathcal J_p|}{R(p)}-\frac14\right|<\varepsilon,\qquad
 \left|\frac{\log M(p)}{R(p)}-\frac14\right|<\varepsilon
$$
tends to one. **Open in this project.** The [Lean theorem](../../../formalizations/prime-quarter/full/Complete.lean) establishes the two limsups. Its eventual upper bound leaves the lower tail to control.

## What would decide the question?

For each small prime $a$ take all nonempty prefixes $Y$ positive under both rules with multiplicities at most two. Let $D(Y)$ be the sum of products of hare counts over cuts into two ordered pieces, allowing empties. Define $E(Y)$ similarly with three pieces. Keep $D(Y)=a$, and collect distinct nonzero $E(Y)\bmod a$ in $S_a$. Equivalently these are the binary offsets after appending a fresh maximum. Put
$$
 U(y)=\sum_{a\le y,\ a\ {\rm prime}}\frac{|S_a|}a.
$$

The [transfer proof](transfer.md) together with the [inverse argument](../round10/abundance.md) reduces the question to **whether $U(y)=y^{1-o(1)}$ at all large scales**. A lower bound of order $y/\log^{100}y$ would suffice. A fixed power saving on any unbounded sequence would refute the conjecture. A positive answer does not require every prime to have every residue.

## Large side branches and arithmetic records

The [latest research drafts](branches/) raise the proposed prefix threshold to $11/13$ and the proposed typical coefficient to $0.01577$. The [independent choices construction](branches/cube.md) gives 53,248 distinct offsets at one certified prime. The [new counting argument](branches/inventory.md) limits the contribution of large subtrees with few distinct series, even inside unrestricted trees.

## Earlier branching and typical-row drafts

The [new research packet](frontiers/) proposes a necessary prefix threshold of $5/6$ and a typical coefficient of $0.01426$. The [mixed-tree experiment](frontiers/mixed.md) finds seven offsets at one prime above the threshold and gives an upper bound for that entire construction. The [every-prime draft](frontiers/cover.md) raises the polynomial degree to five. These are working arguments with separate computational checks.

## Large moduli and distinct branching

The [review packet](large/README.md) proposes a typical coefficient of $0.01298$ and a necessary prefix range $b>p^{4/5}$ to carry exponent one. An [explicit prime witness](large/prime.txt) has $b>p^{0.969}$ and 16 large leaves surviving even deletion by unlabelled tree shape. The [finite minima](large/forks.md) address necessity at smaller branch thresholds. The [five-factor argument](large/five.md) and its [thinner variant](large/thin.md) leave two arithmetic estimates open. The [arithmetic projection approach](large/projections/README.md) bypasses the collision estimate for a smaller target exponent. Its [remaining test](large/projections/sieve.md) concerns prime placement.

The [projection audit](large/high/README.md) verifies the finite four-slope inequality in Lean and proposes a stronger six-slope exponent. The [new numerator bounds](large/high/spectral.md) and [pair reduction](large/high/pairs.md) leave three signed sums to investigate. Run `bash large/verify.sh --lean` for the large-modulus checks.

## Three-round audit

The [audit and new results](audit/README.md) give a proposed typical coefficient of $0.01265$ by [conditioning on three previous lifts](audit/three.md). The $0.0111$ proof below survived internal review. A [separate counting argument](audit/sharp.md) shows that offsets admitting a witness with $H(Y)\le p^{3/5}$ cannot carry exponent one, even for trees of unrestricted branching depth. This puts the remaining problem beyond the square-root range used by the current placement step. The [minimum prefix counts](audit/prefix.txt) test this restriction through 65,536. Two algorithms agree on all 75,371 minimum counts through 4,096.

## Starting results for the audit

**Lower bound.** The [new projection argument](lower-new.md#7-using-every-pair-of-coordinates) proposes
$$
 U(2y)-U(y)\ \ge\ y^{0.04445}
$$
for every sufficiently large $y$. By the [transfer](transfer.md) this would give at least $\exp(0.0111R(X))$ distinct entries, each at least that large, in all but $O(X^{1-\kappa})$ integer rows in $(X,2X]$, for some $\kappa>0$. This includes a relative density one set of primes. The coefficient is 3,000 times the [earlier proposal](shifts.md) of $0.0000037$. It is an asymptotic lower bound in a draft, with no useful numerical cutoff. It does not estimate the true limiting value.

The key change is to keep the same ambiguous digit across different levels of a random residue and test every pair of coordinates. A [discrete argument](discrete.md) avoids the smoothing step. For the shortest review route read Sections 1 and 3 of [the lower note](lower-new.md) for sampling and word recovery, the discrete proof for the projection, then Sections 6 and 7 for the budget and final passage to primes. Both arguments depend on the same starting records, on the stopping argument and on previous arithmetic work.

**Upper bound for restricted trees.** Retain spare vertices whose hare count exceeds 1,024. The [path estimate](upper-new.md) gives a proposed power saving for offsets admitting a witness with few disjoint large subtrees. The [branching argument](branching.md) extends this to arbitrarily many branches at any fixed branching depth. More precisely, for every fixed $r$, even after deleting $r$ successive terminal layers of branch vertices, offsets admitting a witness with at most $c_r\log p$ remaining branch vertices contribute $O_r(y^{1-\delta})$ for some $c_r,\delta>0$. This depends on a [finite certificate](upper_new.txt) and an analytic argument passing from individual paths to trees.

**Structure.** The [new packing rule](structure.md) proposes the exact least tortoise defect when full joins may be reordered while preserving the hare series. It allows atoms of positive defect. It does not determine the defect of an arbitrarily fixed word. The [old bounds](inventory.md) first separate at prime 701. The [explicit witnesses](structure_check.txt) at 1,583, 2,011 and 2,039 show why the previous construction missed some offsets.

## Computation and its limitations

The two updated algorithms agree on all 75,371 prime–residue pairs through 4,096. The larger run uses the packing rule alone. Its interpretation as the complete inventory depends on the structural proof and the implementation. The exponent in the last column is $\log_2(U(y)/U(y/2))$.

| $y$ | Primes | Pairs | $U(y)$ | Local exponent |
|---:|---:|---:|---:|---:|
| 512 | 97 | 2,180 | 10.3807 | 0.7101 |
| 1,024 | 172 | 6,932 | 16.6100 | 0.6781 |
| 2,048 | 309 | 22,638 | 26.9588 | 0.6987 |
| 4,096 | 564 | 75,371 | 44.2762 | 0.7158 |
| 8,192 | 1,028 | 249,554 | 72.8871 | 0.7191 |
| 16,384 | 1,900 | 852,773 | 122.3866 | 0.7477 |
| 32,768 | 3,512 | 2,915,955 | 207.0167 | 0.7583 |
| 65,536 | 6,542 | 10,122,108 | 354.9013 | 0.7777 |
| 131,072 | 12,251 | 35,522,683 | 615.1186 | 0.7934 |

After seeing the five dyadic cutoffs from 4,096 to 65,536 we chose the descriptive fit $1.744y/(\log y)^{2.4}$. Before reading the next result this predicted $613.7590$ at 131,072. The prediction is 0.221% low. Extrapolating the last local exponent as a fixed power gave $608.4289$. The [intermediate checkpoints](distribution.txt) are cumulative and correlated. No significance is assigned to the decimal exponent or the small prediction error.

There is a structural reason for caution. **No prime below 4,202,500 can even have two disjoint large spare subtrees** at our threshold. The entire table lies in a family for which we have a proposed asymptotic power saving. A [directly verified example](branching.txt) at prime 9,144,323 has two large branches, but we have yet to show that its residue requires branching.

[How to reproduce](experiments.md) · [Per-prime counts](counts.csv) · [Set comparison](comparison.txt) · [Actual residues through 512](offsets.csv) · [Frequency on the best intervals](frequency.md)

## Verification and next target

Run `bash verify.sh --lean` for the Python tests and Lean checks, `bash census.sh` for the short C++ comparison, or `bash verify.sh --full` for the complete replay. [Loss.lean](Loss.lean) and [Pairs.lean](Pairs.lean) check eight lemmas on interval losses, packing feasibility and the weighted inequality with constant $k(k+1)/4$. The [first](loss.txt) and [second](pairs.txt) axiom reports contain only standard Lean axioms. The [three-round audit](audit/README.md) adds eight more Lean lemmas. All sixteen checks cover parts of the arguments. The new asymptotic theorems and the full enumeration remain unformalized.

The decisive task is to count distinct residues from repeated branching. A constructive approach needs enough genuinely different residues at every large scale, surviving collisions after reduction modulo the prime. An upper-bound approach needs a weighted sum uniform in branching depth or a direct bound after identifying coincident offsets. The [weighted catalogue](audit/pressure.md) diverges at exponent two even without repeated large siblings, so a uniform estimate would have to exploit additional constraints or coincidences. An independent audit of the lower projection and inherited inputs is the first priority before quoting the numerical improvement as established.

OpenAI Codex and its agents assisted with arguments, computation and writing. These notes have no independent review. No priority claim is made.
