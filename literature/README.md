# Reading notes · Stack sorting

- Colin Defant and Noah Kravitz, [Stack-sorting for words](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf), *Australasian Journal of Combinatorics* 77 (2020), 51–68. Definition 1.1 defines both maps. Theorem 4.1 supplies unrestricted seeds. The question about 2-uniform words is numbered 5.4 in the journal and 6.4 in the [preprint](https://arxiv.org/pdf/1809.09158#page=21).
- Colin Defant, [Fertility Numbers](https://arxiv.org/abs/1809.04421). The permutation case explains why the assumption k ≥ 2 matters.
- Olivia Chen, Michael Luo and Jerry Zhang, [A Disproof of Two Conjectures on Stack-Sorting Maps for Words](https://link.springer.com/article/10.1007/s00026-025-00791-w). The conjectures concern the number of iterations needed to sort a word. Fertility counts inputs giving a particular output after one pass.

[Detailed literature screen and limits](https://github.com/RudiksChess/stack-sorting-fertility/blob/main/RESEARCH.md)

## Simultaneous preimage counts

For the follow-up research see the [envelope audit](envelope-review.md), [window conjecture](middle-windows.md), [single-coefficient argument](middle-one-coefficient.md) and [multiplication table at six](middle-edge-six.md).

The [preprint and reading guide](../research-notes/simultaneous/README.md) connect the following arguments to the [selected Lean checks](../formalizations/modular-cuts/README.md). Run [the transcript checker](verify_modular_cuts.py) to repeat the computational tests.

- [Fixed endpoint classification](middle-classification.md), [small exact spectra](middle-small.md), [hand proof](middle-elementary.md), and [growth bounds](middle-growth.md).
- [Every stack capacity at once](uniform.md), [the double-occurrence case](universal.md), [optimal order for permutations](permutation-linear.md), and [one repeated label](one-double-image.md).
- [Sharp five-coefficient thresholds](branch-global.md) combining the [prime five](branch-five-local.md), [prime seven](branch-seven.md) and [larger prime checks](branch_tail.py).

## Research directions

The [frontier review](where-to-go-next.md) compares the latest drafts with the literature. The [intermediate-capacity argument](capacity-fibers.md) has a [finite verification script](check_frontiers.py). Both notes are drafts.

The [class spread test](typical-class-spread.md) gives a sufficient large-sieve estimate for prime hits and a [reproducible census](class_spread.py) for mixed trees. The typical quarter remains open.

[Prescribing cut coefficients on almost every prime row](local-branching.md) gives an eleven-donor threshold for the standard family, a fixed-order character sum argument, and two prime-row transfers. See the [exact finite checks](local_branching.txt).

[Sharp branch thresholds](branch-threshold.md) gives the [Lean-verified arithmetic classification](../formalizations/branch/README.md) of 11, 8 and 7 branches by the number of available matched operations. The [finite certificate](branch_threshold.py) includes a counterexample to six branches at modulus 29,575.

The [falsification report](branch-referee.md) gives a second proof strategy and a squarefree variant. See the [prior work comparison](branch-priority.md) for limits on novelty. The [higher-order study](branch-higher.md) includes candidate results for four and five coefficients and a [Lean proof of the algebraic obstruction](../formalizations/branch/Higher.lean) at six coefficients. The [exact image modulo 25](branch-image.md) describes which six-coefficient tuples occur and gives the sharp local threshold of sixteen branches.
