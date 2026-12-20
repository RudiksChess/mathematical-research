# Sharp thresholds for three branch coefficients

This directory contains Lean proofs for Rudik Rompich's research project. OpenAI Codex developed the arguments, formalization and accompanying checks. “Rompich's branch theorem” is a working name. See the [mathematical draft](../../literature/branch-threshold.md), [attempts to falsify it](../../literature/branch-referee.md), [literature comparison](../../literature/branch-priority.md) and [higher coefficients](../../literature/branch-higher.md).

## What has been proved

[MainBranch.lean](MainBranch.lean) contains the main statements. In `Branch.expanded`, for every modulus greater than one coprime to six, prescribe a unit product and an arbitrary residue for the sum of $(x^2+2-3x^{-2})/48$ over the factors, plus $2j$. One integer $j$ must work across all prime powers. It lies between zero and the smaller of the budget and the number of factors. Factors are units and may repeat.

| Budget | Least universal length | Witness against one fewer factor $(m,H,v)$ |
|---|---:|---|
| 0 | 11 | $(25,1,10)$ |
| 1 or 2 | 8 | $(175,52,36)$ |
| At least 3 | 7 | $(29575,1,14551)$, even with six corrections |

`Branch.raw_classification` proves the same thresholds for the original three polynomial coefficients, with odd representatives at least nine and padding at least two. The [definition and equivalence](Padding.lean) use truncated multiplication of triples. Deriving the series from the stack-sorting maps on words remains a written argument, supported by direct examples. This result gives no lower bound for arbitrary words.

In [Higher.lean](Higher.lean), `Branch.Higher.no_order_five` excludes $1+X^5$ through degree five modulo 25 from all products of the specified generators, even with unlimited corrections. For $X=z-1=u/(1-u)$, $X^5=u^5$ through degree five. [Fiber.lean](Fiber.lean) proves the stronger restriction that any two such products with identical first five coefficients and a unit constant have equal sixth coefficients modulo five. The [image note](../../literature/branch-image.md) proves sharpness using extra padding and gives a separate finite certificate for the exact attainable fraction. The change of variables and interpretation as words are explained in the higher-order note. The proposed positive results for four and five coefficients and the squarefree refinement are outside the Lean proofs.

## Reproduce the verification

From the repository root with Bash, elan and Python 3 installed, run

    bash formalizations/branch/verify.sh --cache

The script uses the toolchain and pinned mathlib dependencies in [prime-quarter](../prime-quarter/lakefile.toml). The first run may download dependencies. Omit `--cache` when mathlib artifacts are already available. The build creates fresh temporary Lean outputs, treats warnings as errors, checks the exact axiom lists for seven declarations and compares three Python runs with their saved output. See the [recorded run](verification.txt).

## Proof map and trust

1. [Core](Core.lean) scales the sum by 48. [Normalization](Normalization.lean) and [Padding](Padding.lean) return to the unscaled list equation and coefficient triples.
2. [Graph](Graph.lean), [Energy](Energy.lean), [Moment](Moment.lean) and [Amplify](Amplify.lean) bound two fourth moments by counting collisions and rescaling characters. [Count](Count.lean), [Margin](Margin.lean) and [Represent](Represent.lean) prove that regular representations exist at primes at least 512. This argument avoids assuming any external exponential sum estimate. The written referee note uses a sharper numerical cutoff.
3. [Finite](Finite.lean) handles smaller primes and the shared corrections at 5 and 7. [Lift](Lift.lean) lifts regular representations to prime powers. [Global](Global.lean) combines them by the Chinese remainder theorem.
4. [Lower](Lower.lean) excludes the three smaller lengths by exhaustive finite recurrences including singular solutions. [Threshold](Threshold.lean) combines the bounds.
5. The main proofs trust seven native computations in addition to the usual Lean axioms. They occur in `Finite` and `Lower`. The native compiler is part of the trust base. The large-prime theorem, raw coefficient equivalence, higher-order obstruction and fiber restriction have no native dependencies. [AuditBranch](AuditBranch.lean) prints the dependencies and [audit.py](audit.py) checks them.
