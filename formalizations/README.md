# Formal proof index

| Result | Lean source | Scope |
| --- | --- | --- |
| Uniform fertility spectra | [Function.lean](https://github.com/RudiksChess/stack-sorting-fertility/blob/main/Fertility/Function.lean) | Totality, functionality and the main theorem for each map |
| Natural deduction | [Completeness.lean](https://github.com/RudiksChess/lean_execution/blob/main/Thesis/Prop/Completeness.lean) | Classical propositional logic with negation and implication |
| Quicksort | [Quicksort.lean](https://github.com/RudiksChess/lean_execution/blob/main/Thesis/Sort/Quicksort.lean) | Sortedness and permutation |

The two repositories pin their own Lean toolchains. Follow their local build instructions. For the stack-sorting paper, run `bash scripts/audit.sh` inside its repository to check the main declarations and their axiom dependencies.

## Community contributions

Selected merged contributions to [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) concern proof maintenance.

- [PR 6431](https://github.com/leanprover-community/riemann-hypothesis/pull/6431) replaces nine extended rewrites with term proofs in the p-adic comparison library.
- [PR 1493](https://github.com/leanprover-community/riemann-hypothesis/pull/1493) removes local elaboration options in étale cohomology.
