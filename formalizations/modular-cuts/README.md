# Lean checks for modular cuts and middle spectra

Companion to the [research manuscript](../../research-notes/simultaneous/README.md) and the [five-coefficient branch draft](../../literature/branch-global.md). These formalizations cover selected implications and calculations. They do not prove the full paper in Lean.

Run from the repository root.

    bash formalizations/modular-cuts/verify.sh --cache

With the required mathlib modules already cached, omit the option. The runner uses the toolchain and dependency paths of [prime-quarter](../prime-quarter), compiles fresh local objects in a temporary directory, treats warnings as errors and checks the printed axiom reports. The only accepted dependencies in those reports are propext, Classical.choice and Quot.sound.

| Files | Statement checked | Remaining written steps |
|---|---|---|
| [Universal](Universal.lean) | Separation of two power series over a commutative ring with unit determinant | Word operations and the numerical seed |
| [Channel](Channel.lean) and [Separator](Separator.lean) | Triangular mixing for arbitrarily many rows. The normalized seed has unit diagonal and vanishes above it. | Realizing the scalar multipliers, deriving the seed from a word and completing its alphabet |
| [OnePair](OnePair.lean) and [TwoPairs](TwoPairs.lean) | Formal series factorizations used with one and two doubled labels | Permutation parity, word interpretation and lengths |
| [MiddleBounds](MiddleBounds.lean) | Exclusions at hare endpoints six and nine for the generated state relation | Reduction from words to states and all positive constructions |
| [GapBudget](GapBudget.lean) | Optimization for powers of three and twice those powers under the retention hypotheses | Retention criteria and the growth theorem |
| [Seven](Seven.lean) | Mixed lower bound from normalized binomial donor lists at 25 and 49 | Translation to the normalized targets and period reduction |
| [SevenUpper](SevenUpper.lean) and [SevenLift](SevenLift.lean) | Projected counts, slopes, rank and finite quadratic choices at seven | Analytic lifting, remaining primes, and the global upper bound |

The [computational checks](../../literature/verify_modular_cuts.py) are separate from Lean. In particular the finite coverage calculation at primes 11 through 113 uses Python.
