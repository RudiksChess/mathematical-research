# Divisor recovery in Lean

[Ledger.lean](Ledger.lean) treats a padded parent as a list of positive integer exponents with repetitions. Its ordinary lift replaces each exponent $u$ by the consecutive integers from $2$ to $u+1$. No realizability assumption on the list is needed.

* `lift_count`, `lift_linear` and `linear_record` prove the child count and linear sum formulas, and recover $S_2\bmod a$ from the child record.
* `strict` and `decompose` prove $0\le i<d$ and $ai+r>0$ for a list attaining both endpoints $j,j+d$ with $j,d>0$.
* `endpoint` and `divisor` prove [equation (4)](ledger.md#4-recovering-the-integer-part-from-a-divisor) and the divisibility of its positive right side by $j+d$.
* `mass_unique` proves uniqueness of the list length at given endpoints, first sum, index, remainder and interior sum. `sparse_unique` proves that when only the two endpoints occur, any two such lists agree up to permutation.

The combinatorial sum over divisors, cumulant bounds and asymptotic interpretation in [the note](ledger.md) remain written mathematics. This file uses only Lean's standard library.

Run `bash verify-lean.sh` here with the Elan toolchain `leanprover/lean4:v4.29.0` installed. The [verifier](verify-lean.sh) checks a clean source copy with warnings treated as errors, including two concrete examples. The [recorded run](lean.txt) passed 11 axiom audits, allowing only `propext`, `Classical.choice` and `Quot.sound`.
