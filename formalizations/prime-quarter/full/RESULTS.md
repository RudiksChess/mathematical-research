# Verification record

15 December 2026 · Lean 4.35.0 · arm64 macOS

[`Quarter.quarter`](Complete.lean) compiled without a prime-distribution or word-combinatorics hypothesis. The final [theorem and axiom output](theorem.txt) shows just the standard three axioms. An additional [statement check](Challenge.lean) expands the row in terms of `Fertility.run`, the two modes, distinct preimage counts, and a common nonempty word. Lean accepts `Quarter.quarter` directly as a proof of this statement. See the [expanded output](challenge.txt).

## Evidence

| Check | Result |
| --- | --- |
| Lean 4.29 core | Compiled, 28 declarations audited, 28 local modules replayed |
| Lean 4.35 core | Compiled, [28 declarations audited](core.txt) |
| Compact nonvanishing proof and the uniform prime estimate | Built together from the pinned source revisions |
| Unified build | `lake build Complete` passed with 9,903 jobs including cached dependencies |
| Final declarations | Six checks passed, including `Quarter.quarter` |
| Unified kernel replay | [60 modules replayed](replay.txt) with the Lean kernel using their imported environments |
| Expanded statement | `prime_row_challenge` passed the same axiom check |
| Finite adversarial tests | [425,062 forward inputs](../adversary.txt) through length eight |

The replay command was `lake env leanchecker -v Complete PrimeSupply Quarter ErdosGRH Joint Fertility`. It covers the local proof, the two word libraries and the imported prime estimate modules. The compact GRH project was built locally. The separate replay above excludes its internal modules and Mathlib. For independent verification of that exact compact revision see [MIT](https://math.mit.edu/~drew/shortgrh/) and [Waterloo](https://mrubinst.github.io/grh-lean-compact-check/).

The checker rejects additional axioms, including `sorryAx`. The jobs count includes dependencies and does not measure the number of new mathematical results. The build emitted warnings, including deprecations and style diagnostics. These checks establish the stated Lean proposition. The correspondence with the intended mathematical problem and the written proofs still warrant independent human review.

## Provenance

The [unified lock file](lake-manifest.json) pins Mathlib at [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The proof uses the following chain.

1. [The compact development](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean) supplies `LFunction_ne_zero_of_half_lt_re` for all positive moduli and characters.
2. [Banthia's progression estimate](https://github.com/anotb/grh-bridge-lean/blob/ab0e8163e21bc233c03754a61094256d8d1bb962/ErdosGRH/Bridge/PsiAP.lean) gives the uniform fourth-power logarithmic error from that nonvanishing theorem.
3. [PrimeSupply](../PrimeSupply.lean) and [Abundance](../Quarter/Abundance.lean) give the lower bound. [Main](../Quarter/Main.lean) gives the upper bound by word decomposition.
4. [Limits](../Quarter/Limits.lean) and [Complete](Complete.lean) assemble both real limsups.

The [word library lock file](../lake-manifest.json) pins joint fertility at [978bf0b1](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77) and uniform fertility at [ef4b10c9](https://github.com/RudiksChess/stack-sorting-fertility/tree/ef4b10c9fc8605f5471339567969b3abc9f3d580). The [preparation script](prepare.py) copies the files and makes proof-only version adaptations. A fresh assembly was compared to the sources in the tested workspace.

Run `bash full/verify.sh --replay` from the [project directory](../README.md) for the unified build. This check addresses the leading constant alone. No priority claim, submission, or external review is implied.
