# Formal proof index

[Modular cuts and middle spectra](modular-cuts/README.md) covers the fixed-endpoint classification on actual words and selected steps of the modular construction in the [simultaneous counts preprint](../research-notes/simultaneous/).

| Result | Lean source | Scope |
| --- | --- | --- |
| Branch coefficients | [Proof guide](branch/README.md), [statements](branch/MainBranch.lean), [audit](branch/verification.txt) | Exact 11, 8 and 7 thresholds for the modular family, plus a six-coefficient obstruction. The threshold proof uses seven native decisions. |
| Prime and composite rows | [Classification](prime-quarter/Rows.lean), [axioms](prime-quarter/rows.txt) | For indices at least two, a row is finite exactly at primes and cofinite at composites |
| Prime-row quarter | [Formalization](prime-quarter/README.md), [axiom checks](prime-quarter/Audit.lean) | Both prime-row limsups equal 1/4 in the unified Lean build. The core also proves finiteness for every prime |
| Joint fertility | [Construction](https://github.com/RudiksChess/joint-fertility/blob/main/Joint.lean), [optimality](https://github.com/RudiksChess/joint-fertility/blob/main/Joint/Optimal.lean), [density](https://github.com/RudiksChess/joint-fertility/blob/main/density/Density.lean) | Joint counts, minimal universal scale and density one |
| Uniform fertility spectra | [Function.lean](https://github.com/RudiksChess/stack-sorting-fertility/blob/main/Fertility/Function.lean) | Totality, functionality and the main theorem for each map |
| Natural deduction | [Completeness.lean](https://github.com/RudiksChess/lean_execution/blob/main/Thesis/Prop/Completeness.lean) | Classical propositional logic with negation and implication |
| Quicksort | [Quicksort.lean](https://github.com/RudiksChess/lean_execution/blob/main/Thesis/Sort/Quicksort.lean) | Sortedness and permutation |

The repositories pin their own Lean toolchains. Follow their local build instructions. For the joint paper, run `bash scripts/verify.sh` in its repository. For the uniform paper, run `bash scripts/audit.sh` inside its repository to check the main declarations and their axiom dependencies.

## Community contributions

In November 2026, [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) merged 35 of my pull requests. The [full list of merged contributions](https://github.com/leanprover-community/riemann-hypothesis/pulls?q=is%3Apr+is%3Amerged+author%3ARudiksChess) includes proof simplifications and reuse of existing lemmas. Read about the wider project in [*Science*](https://www.science.org/content/article/inside-global-effort-make-sense-ai-s-massive-riemann-proof).

- [PR 6431](https://github.com/leanprover-community/riemann-hypothesis/pull/6431) replaces nine extended rewrites with term proofs in the p-adic comparison library.
- [PR 1493](https://github.com/leanprover-community/riemann-hypothesis/pull/1493) removes 24 local elaboration settings across 22 files in étale cohomology without changing theorem statements.
