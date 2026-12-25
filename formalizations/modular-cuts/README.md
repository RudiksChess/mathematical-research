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
| [GapBudget](GapBudget.lean) | Abstract list optimization for two sequences | See the concrete search below |
| [Seven](Seven.lean) | Mixed lower bound from normalized binomial donor lists at 25 and 49 | Translation to the normalized targets and period reduction |
| [SevenUpper](SevenUpper.lean) and [SevenLift](SevenLift.lean) | Projected counts, slopes, rank and finite quadratic choices at seven | Analytic lifting, remaining primes, and the global upper bound |

## General classification

Start with the [audit](../../research-notes/simultaneous/audit.md). The last row states the classification at the level of the actual extremum, with the remaining word hypotheses explicit.

| Files | Result and scope |
|---|---|
| [GapSearch](GapSearch.lean) | Concrete stack simulation, bounded gap test, existence and maximality of the finite search, singleton witness, and exact optima for powers of three and twice those powers. This exhaustive specification favors verification over speed. |
| [WordFibres](WordFibres.lean), [WordCuts](WordCuts.lean), [WordPositive](WordPositive.lean) | Stack conservation, a duplicate-free enumeration of precisely the preimages, all consecutive nonempty cuts exactly once, and the criterion for a positive coefficient. |
| [WordOrders](WordOrders.lean) | A nonempty word of length n has top coefficient one at degree n−1 and zero coefficients above. The first positive index exists uniquely. The Boolean test implements the stated order conditions. |
| [GapSchedule](GapSchedule.lean) | Concrete prime-factor arithmetic, the one-gap test for positive optimum and the number of single and double operations needed. The prime and upper consequences here take traces as input. |
| [EndpointUpper](EndpointUpper.lean), [EndpointTerminal](EndpointTerminal.lean), [EndpointCount](EndpointCount.lean) | Trace induction, list feasibility, normalization, three-slot bound and upper cardinality estimates from local decomposition data. |
| [EndpointShort](EndpointShort.lean) | The improved short-gap and terminal cutoffs from local slot counts and refinement hypotheses. These estimates are independent of the main verification chain. |
| [DivisorGrowth](DivisorGrowth.lean), [EndpointLower](EndpointLower.lean) | Uniform divisor bound and parameter recovery. The power estimate assumes just the corresponding divisibilities, positivity, pair formula and output membership at polynomial scale. |
| [EndpointClassification](EndpointClassification.lean) | Two-sided finite inequalities for any supported set containing the parameter family. |
| [WordSpectrum](WordSpectrum.lean) | Defines the maximum over complete endpoint records. Proves the three cases given upper traces and the relevant lower witnesses. Establishing these hypotheses uniformly for all large alphabets is open in Lean. |

The [computational checks](../../literature/verify_modular_cuts.py) are separate from Lean. In particular the finite coverage calculation at primes 11 through 113 uses Python.
