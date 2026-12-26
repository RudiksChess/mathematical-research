# Verification of the six preprints

**Rudik Rompich · 25 December 2026**

All six preprints have public Zenodo records. These checks concern the mathematical statements described below. They do not certify novelty, journal acceptance or independent peer review. OpenAI Codex and its agents assisted with the proofs, code, manuscripts and checks.

| Record | Verified in Lean | Limits |
|---|---|---|
| [Simultaneous counts](https://zenodo.org/records/25645597) | [WordOverall](../formalizations/modular-cuts/WordOverall.lean) and [WordLowerSpectrum](../formalizations/modular-cuts/WordLowerSpectrum.lean) check the power bounds and infinite-spectrum criterion. | The limit argument and parts of the modular construction remain written proofs. |
| [Sharp thresholds](https://zenodo.org/records/25434745) | [Lean 4.29](../formalizations/branch/MainBranch.lean) verifies the sharp 11, 8 and 7 lengths and the polynomial triple equivalence. | Seven finite decisions rely on the native compiler. Higher-order investigations are separate. |
| [Uniform words](https://zenodo.org/records/25224505) | The individual spectra, each at every fixed multiplicity at least two. Five declarations audited in the [uniform project](https://github.com/RudiksChess/stack-sorting-fertility/tree/3f9ad41ff591049e64f164c81aa51710a9962557). | The two maps can have different targets. The paper's length bound is a written proof. |
| [Joint fertilities](https://zenodo.org/records/25224601) | The joint construction, optimal universal factor four, composite diagonal and density one. Nine core and two density declarations audited in the [joint project](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77). | Finite searches for prime diagonals give no general exclusion. |
| [Prime and composite rows](https://zenodo.org/records/25266561) | [Classification](../formalizations/prime-quarter/Rows.lean) for every index at least two, including the full composite tail. Four declarations audited. Also [seven inclusions at 17](../research-notes/fertility-frontiers/round5/Row17.lean). | The explicit bound in Theorem 1, growth theorem and generating function argument are written proofs. Exclusions at 17 also use enumeration. |
| [The sharp quarter](https://zenodo.org/records/25266600) | [Both leading limsups](../formalizations/prime-quarter/full/Complete.lean) and the [expanded statement](../formalizations/prime-quarter/full/Challenge.lean). | The matching secondary term and simultaneous lower bound for at least $\sqrt X$ primes per interval remain written arguments. |

## What was rerun

The [simultaneous counts checks](../research-notes/simultaneous/) cover 96 Lean modules with standard axiom reports and 24 reproduced Python transcripts. The [v1.0 PDF and ZIP](https://doi.org/10.5281/zenodo.25645597) downloaded from Zenodo match the [release SHA-256 hashes](zenodo-sha256.txt). The [window](../literature/middle-windows.md) and [envelope](../literature/envelope-review.md) extensions await review.

    python3 -EB research-notes/simultaneous/check_manuscript.py
    python3 -EB literature/verify_modular_cuts.py
    bash formalizations/modular-cuts/verify.sh --cache

The [sharp thresholds archive](branch/sources.zip) passed a clean build using cached mathlib dependencies. The [finite check](branch/check.py) reproduced the printed tables and the [proof audit](../formalizations/branch/verification.txt) records the dependencies.

The two older projects were checked at the commits linked above. The prime-quarter core used Lean 4.29.0. The unified Lean 4.35.0 workspace was compared with a newly assembled copy of the source tree before building with its existing dependencies. The 28 core declarations, six final declarations and one expanded statement passed the unified axiom checks. The additional kernel replay checked [60 modules](../formalizations/prime-quarter/full/replay.txt) against their imported environments. The replay did not independently recheck Mathlib or the internal modules of the imported compact nonvanishing proof. See the [build record](../formalizations/prime-quarter/full/RESULTS.md) for details.

The preprint programs reproduced the row enumeration and sharp-quarter checks. All 34 Lean files under the research notes were covered by the early review suite, rounds 10–17 and the typical-quarter suites. The two new PDF files were built from their standalone LaTeX sources. Both Zenodo source archives were extracted and checked against their manifests. The packaged finite tests were run again. Each archive includes its own reproduction guide and pinned dependency information.

## Reproduction

With the three project directories side by side, run from the root of mathematical-research. Install the pinned Lean toolchains through elan, along with Python 3.9 or newer and pdfLaTeX. The full build needs network access and substantial disk space.

    (cd ../stack-sorting-fertility && bash scripts/audit.sh)
    (cd ../joint-fertility && bash scripts/verify.sh)
    (cd formalizations/prime-quarter && bash verify.sh --replay)
    (cd formalizations/prime-quarter && bash full/verify.sh --replay)
    (cd publications/prime-rows && python3 -B package.py && python3 -B check_rows.py | diff -u table.txt -)
    (cd research-notes/fertility-frontiers && bash quarter/verify.sh && bash verify.sh --lean)
    (cd research-notes/fertility-frontiers && for r in 10 11 12 13 14 15 16 17; do bash round$r/verify-lean.sh || exit 1; done)
    (cd research-notes/fertility-frontiers/typical-quarter && bash verify.sh --lean && bash large/verify.sh --lean)
    bash formalizations/branch/verify.sh --cache
    python3 -EB publications/branch/check.py | diff -u publications/branch/checks.txt -
    python3 -B publications/package_zenodo.py
    (cd output/pdf/zenodo && shasum -a 256 -c ../../../publications/zenodo-sha256.txt)

The release hashes apply to the archived bytes. Different compression or TeX versions may change byte-level hashes. Compare the extracted source files if rebuilding elsewhere.

## Research outside the six preprints

The [typical quarter conjecture](../research-notes/fertility-frontiers/typical-quarter/README.md) asks about almost all primes. The proposed typical coefficient of $0.01298$, the stronger six-slope exponent and the high-frequency estimates await review. Lean verifies the [finite projection inequality](../research-notes/fertility-frontiers/typical-quarter/large/high/Projection.lean). The [remaining cancellation problem](../research-notes/fertility-frontiers/typical-quarter/large/high/pairs.md) is open. These notes are separate from the six preprints.
