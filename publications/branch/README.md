# Sharp thresholds for a product and a Laurent sum modulo m

Rudik Rompich · [Zenodo preprint v1.0](https://doi.org/10.5281/zenodo.25434745) · 20 December 2026

[PDF](main.pdf) · [Source archive](sources.zip) · [Lean proof](../../formalizations/branch/MainBranch.lean) · [BibTeX](../../docs/papers/sharp-branch-thresholds/sharp-branch-thresholds.bib)

This paper closes the modular three-coefficient question for the specified family. It makes no claim of priority or optimality for arbitrary words. The higher-coefficient problems are separate.

## Read and reproduce

Run these commands in the directory containing main.tex with Python 3.9 or later and a LaTeX installation.

    latexmk -pdf main.tex
    python3 -EB check.py | diff -u checks.txt -

The finite script uses the standard library. It checks singular lifts in the lower bounds, regularity at 5 and 7 and the 91 intermediate primes from 17 to 511. It separately checks 11 and 13. An empty diff indicates agreement.

## Lean

In the review archive, run the following from the directory containing main.tex with Bash and elan installed. The first run requires network access to fetch pinned dependencies.

    bash lean/verify.sh --cache

In the research repository the full build is available from its root.

    bash formalizations/branch/verify.sh --cache

The archive includes the main theorem modules, an axiom audit and the verification transcript from a clean build using cached mathlib dependencies. The main declarations in MainBranch.lean are Branch.expanded and Branch.raw_classification. The latter uses the three explicit polynomial coefficients from the paper. The main theorem uses seven native decisions, so the Lean compiler is part of the trusted computation.

## Review questions

1. Does the statement capture the intended restriction that one integer j must work at all prime powers?
2. Do the finite tables include every singular possibility in the lower bounds?
3. Is there an earlier result covering this Laurent sum with the same sharp correction budgets?

This draft and its supporting material were developed with OpenAI Codex as described in the manuscript. Zenodo hosts the preprint. It awaits independent review.
