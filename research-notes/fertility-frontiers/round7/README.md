# Prime factors in the joint fertility spectrum

Rudik Rompich · research notes for review · December 2026

A positive integer $n$ has a finite row of tortoise counts on
$k$-uniform words exactly when it has fewer than $k$ prime factors,
with repetitions counted. Otherwise the row contains every sufficiently
large integer. This statement is now verified in Lean for all $k\ge2$.

A row fixes the number of **hare** preimages and varies the number of
**tortoise** preimages of the same target. A $k$-uniform target is a
nonempty word in which each letter present occurs $k$ times. Both maps
use one pass. In the recursive definition hare splits an input at the
first maximum, tortoise at the last. The ground alphabet in Lean is
the natural numbers. Relabelling by increasing ranks has no effect.

## What the kernel checked

| Claim | Entry point |
| --- | --- |
| The two directions for every positive $n$ and $k\ge2$ | [PrimeCount.lean](PrimeCount.lean) · `Threshold.threshold` |
| The same dichotomy for any class between uniform words and words whose maximum occurs $k$ times | [Dichotomy.lean](Dichotomy.lean) · `Threshold.dichotomy` |
| Every pair $(0,t)$ and $(n,0)$ is attained on uniform words | [Axes.lean](Axes.lean) · `zero_row` and `zero_column` |

For example, $12=2^2\cdot3$ gives cofinite rows at multiplicities
two and three and finite rows at all higher multiplicities. The formal
theorem does not need a primality oracle. It groups a product into
$k$ integers at least two. The function `bigOmega` is defined using a
longest such factorization, with the empty factorization allowed for
one. The theorem `prime_product` proves that its value is the length
of an actual product of primes by ruling out any further split.
The development does not require a separate uniqueness-of-factorization
theorem.

The definition `Row` uses the distinct inverse inputs of the actual
sorting functions from the pinned repositories. A certificate lists
the inputs with no repetitions. `Bdd` means bounded above, equivalent
to finiteness in the natural numbers. `Tail` means membership of every
integer above some threshold. The empty target is excluded.

## How the formal proof works

The [earlier approach](../round6/finite.md) obtained a sharper numerical
bound. For the classification a simpler proof avoids balance estimates
and the crossing lemma. For nonempty $X$, let $C_i(X)$ be the
hare-weighted number of weak cuts into $i+1$ pieces. Write $v$ for
the first index with positive weight and $\lambda=C_v(X)$.
The new estimate is
$$
 2(C_{v+1}(X)-\lambda)\ \ge\ |X|+v+1 .
$$
Hence a spare cut bounds the length of the relevant piece by twice
the hare count. At a forced boundary, the first two nonzero coefficients
give an additive lower bound. At a terminal maximum the rule follows
from the exact cut recurrence. This leaves a second case in which
every slot is occupied. The difference in the minimum numbers of
cuts for the two maps then forces a factorization. The equality case
bounds the second count by multiplying bounds on the smaller pieces.

* [Series](Series.lean), [Leading](Leading.lean) and [Lifts](Lifts.lean)
  derive finite convolution, separated-maximum and terminal-run
  identities from the inverse rules. All sums use natural numbers.
* [Mass](Mass.lean) proves the length inequality. [Words](Words.lean)
  builds the recursive certificates on arbitrary nonempty words.
  [Trace](Trace.lean) proves factor grouping, the induction on those
  certificates and a bound on the number of candidate inputs.
* [Preparation](Prep.lean) and [padding](Padding.lean) handle the
  multiplicities of every letter, including even $k$ when the remaining
  factors are all three. [Assembly](Assembly.lean) combines them.
  [Identity](Identity.lean) proves its hypotheses on actual scores and
  obtains the cofinite result for $k\ge3$. For $k=2$ we use the
  earlier Lean theorem `Joint.composite_row`.
* [Dichotomy](Dichotomy.lean) puts both directions together. Its
  explicit bound on a finite row is $((2n+1)^{2n+1})^n$.
  The stronger $2^{(\log_2(2n))^2/4}$ remains a written argument.

## Beyond the kernel-checked theorem

* An [adversarial review](review.md) gives a second counting argument
  for the terminal run and a sharper **written** result. For uniform
  words and $1\le n<2^k$, the only rows allowing a positive second
  count are $1,2^{k-1},3\cdot2^{k-2}$, and in these rows the only
  positive count is one. Thus the first positive row permitting a
  second count greater than one is $2^k$. [Checks](initial.tsv)
  cover 117,802 normalized targets ending in a full maximum run
  through length 12, and 58 extremal examples.
* The [extension to label-dependent tie choices](mixed.md) proves a
  finite bound for ordered choices and gives a construction using
  three letters on which the maps differ. With the largest letter
  active, two such letters cannot give an unbounded positive row.
  One reversed tie choice below the maximum permits infinitely many
  entries even in row $k+1$. See [mixed tests](mixed.txt) and the
  [forward replay](forward.tsv). These are written proofs with
  computational checks.
* The [literature review](literature.md) separates the joint question
  from existing results on individual spectra. No priority claim
  is made. The review was performed with AI agents. Independent
  assessment by outside mathematicians is still pending.

## Reproduce

Use Python 3.9+ with assertions enabled. The verification scripts
require Bash. Run from this directory.

~~~bash
bash verify.sh
bash verify-lean.sh
~~~

The second command needs Lean 4.29.0 and two local Git repositories
containing the pinned commits. It exports pristine source files with
Git, then checks all modules in a new temporary directory using only
Lean and Std. It neither reuses project build artifacts nor modifies
the two checkouts. The expected output is in [lean-audit.txt](lean-audit.txt).
All eight audited results depend only on propositional extensionality,
classical choice and quotient soundness.

The defaults use a sibling checkout of [joint-fertility at
978bf0b](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77)
and its Lake dependency [stack-sorting-fertility at
ef4b10c](https://github.com/RudiksChess/stack-sorting-fertility/tree/ef4b10c9fc8605f5471339567969b3abc9f3d580).
For separate clones, use the following command.

~~~bash
JOINT_ROOT=/path/to/joint-fertility \
UNIFORM_ROOT=/path/to/stack-sorting-fertility \
bash verify.sh --lean
~~~

The earlier packet's verification script also runs this round.
These notes and the Lean sources were developed with OpenAI Codex
and its agents. The computational checks, the formal theorems and
the written extensions have distinct scopes.
