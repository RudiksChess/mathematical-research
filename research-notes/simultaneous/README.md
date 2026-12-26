# Simultaneous preimage counts for stack sorting with bounded repetition

**Rudik Rompich · 25 December 2026 · Preprint v1.0 · Awaiting independent review**

[Zenodo v1.0](https://doi.org/10.5281/zenodo.25645597) · [Read the 26-page paper](main.pdf) · [LaTeX](main.tex) · [Lean scope](../../formalizations/modular-cuts/README.md) · [Verification runner](../../literature/verify_modular_cuts.py)

For a target word, let $T,M,H$ count its preimages when the stack can hold one, two or three equal letters in a run. A cut record counts preimages after splitting the output into consecutive pieces. The central question is how much the endpoint records determine.

[Classification audit](audit.md) · [Literature comparison](../../literature/middle-priority.md) · [Candidate bounds at every degree](../../literature/middle-envelope.md)

The [word-level proof](../../formalizations/modular-cuts/WordOverall.lean) and [infinite-spectrum criterion](../../formalizations/modular-cuts/WordLowerSpectrum.lean) now cover the fixed-endpoint classification. The [envelope audit](../../literature/envelope-review.md) and the [high-degree windows](../../literature/middle-windows.md), [single coefficients](../../literature/middle-one-coefficient.md) and [linear coefficient at six](../../literature/middle-edge-six.md) are separate research drafts.

## Where to start

| Pages | Claim in the preprint | How to test it |
|---|---|---|
| 1, 8–9 | Two explicit words share their complete endpoint records and give $(T,M,H)=(1,9,9)$ and $(1,10,9)$. | [Forward rule and independent inverse recurrence](../../literature/middle_power.py) |
| 11–16 | With $T=1$, the first positive $H$ giving infinitely many middle counts is six. The paper classifies all nine smallest positive endpoints. | [Finite overestimate with 533 states](../../literature/middle-small.md) and [two-coefficient induction](../../literature/middle-elementary.md) |
| 17–21 | A finite optimization for fixed $H>1$ determines whether the middle spectrum is infinite. It gives exponent one at six and three at nine, even at common complete endpoint records. | [List test and construction](../../literature/middle-classification.md), [sample witnesses](../../literature/classification.txt) and [growth estimates](../../literature/middle-growth.md) |
| 2–7, 22–25 | With $b\ge2$ copies of each letter, all $b$ cut records can be prescribed simultaneously modulo $m$, through degree $k$, on every sufficiently large alphabet. For fixed $b,m$ the minimum threshold grows linearly in $k$. | [Constructive proof](../../literature/uniform.md), [witness program](../../literature/uniform.py) and [direct word tests](../../literature/uniform_audit.py) |

The direct constructor implements the earlier, larger size bound. The linear bound in the manuscript is a separate argument. All exact counts in the modular construction can be positive even when their residues vanish. This gives no primality guarantee.

## Further results

- [Powers of two](../../literature/middle-powers-two.md), [odd prime powers](../../literature/middle-odd-powers.md) and [mixed powers of two and three](../../literature/middle-mixed.md) evaluate the list test on infinite families. The first power of two with infinite middle spectrum is 64.
- [Permutation parity](../../literature/permutation-jets.md), [quadratic construction](../../literature/permutation-quadratic.md) and [linear construction](../../literature/permutation-linear.md) describe the attainable jets for permutations. See [linear consequences](../../literature/linear-corollaries.md).
- For a repeated label, see the [diagonal construction](../../literature/one-pair.md), [exact one-double image](../../literature/one-double-image.md) and [minimum repetitions for independent hare and tortoise data](../../literature/two-pairs.md).
- [Double-occurrence words](../../literature/universal.md) include a 15-label counterexample to extending the restricted family's obstruction to all words. The [five-coefficient branch result](../../literature/branch-global.md) uses a different hypothesis. Its unrestricted correction budget still needs 54 branches in that family. This statement concerns branch parameters, not alphabet size.

## Reproduction

From the repository root, run the following commands with Python 3.10 or newer and the project's pinned Lean toolchain.

    python3 -EB research-notes/simultaneous/check_manuscript.py
    python3 -EB literature/verify_modular_cuts.py
    bash formalizations/modular-cuts/verify.sh --cache

The [quick check](check_manuscript.py) verifies Figure 1, all 45 coefficients at each endpoint, four example gaps and the two mixed-modulus branch obstructions. The longer Python runner compares regenerated output with checked-in transcripts. The Lean runner compiles into a temporary directory and checks the reported dependencies of selected theorems. For the fixed-endpoint classification the passage from power inequalities to the real logarithmic limit is in prose. Other parts of the manuscript, including the general modular construction, still require the written arguments.

To rebuild the paper, run twice in this directory.

    pdflatex -interaction=nonstopmode -halt-on-error main.tex

The vector figure is included. Its optional [generator](make_figure.py) uses ReportLab. The body and bibliography are self-contained in the LaTeX source.

## Review priorities

1. Check the capacity-two crossing split and the normalization of orders in Sections 13–16.
2. Check list inheritance when a run has more available slots than required, and verify the cost of the crossing term in Sections 18–19.
3. Check that balancing the multiplicities of the scalar factors really fixes the size independently of the high-coefficient choices in Sections 23–25.
4. Compare with the literature on preimages of bounded-repetition stacks before making any novelty claim.

OpenAI Codex and its parallel agents developed these arguments, tests and text under Rudik Rompich’s direction. This preprint has not undergone independent peer review.
