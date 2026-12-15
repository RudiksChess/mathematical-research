# Review guide and literature comparison

**Rudik Rompich · Round seventeen · December 2026**

The proposed main result is a statement about the joint image of two functions on target words. A single target has a pair of preimage counts. Holding the first coordinate fixed defines a row. A count of possible targets, or of histories producing targets, does not suffice to lower bound the number of different second coordinates.

## 1. What is needed from earlier work

The [word identities](../round8/construction.md) and the [prime-row draft](../../../publications/prime-rows/main.tex) supply the interpretation of products and lifts. For review the essential chain is as follows.

1. A separated join multiplies cut series. Tight padding multiplies the hare series by $z^s$, and a fresh maximum then gives $z^2(z^sP-P(1))/(z-1)$. In the ordinary construction the series remain common. The [side-factor family](../round10/polynomials.md) proves these histories have nonnegative, decodable polynomials. It also shows when doubled letters may be used with only positivity of the other count.
2. Unit means that the first derivative at one is coprime to the count. For the inventory, two words at the same count with different unit residues count separately. This convention is essential in all mass estimates.
3. A final word with binary hare sum $m$ and positive hare count can be completed to a double-occurrence target with first coordinate $m$ and second coordinate its tortoise count. The [shared wraps](../round9/transfer.md#sufficiency) preserve the first count, add twice the wrap number to the binary ratio and give a linear function of the wrap number in the second count. The [multiset proof](../round10/abundance.md#sufficiency) recovers a multiset of large primes from the product of these linear values because every smaller cofactor is $X^{o(1)}$.
4. The [upper bound on prime rows](../round8/upper.md#statement) is used only to compare scales. A putative improvement or gap in that upper bound would not affect the construction of the lower bound.

## 2. Suggested order for a skeptical reading

The following tests separate the dependencies. A failure in any one optional strengthening leaves the more basic question testable by a shorter chain.

| Claim under review | What to check first | What can be omitted |
|---|---|---|
| Some fixed positive power by analytic separation | [Modular survival](survival.md), [nonvanishing](separation.md), [terminal saddle](order-saddle.md), [assembly](power.md) | All moment-curve estimates and the explicit numerical exponent |
| Some fixed positive power by real projections | [Moment curve](roots.md), especially Sections 2–4, and the [earlier supplies](../round15/products.md) | The analytic separation proof and the private-prime argument |
| The explicit exponent $10^{-13}$ | [Ordinary law](power.md#1-the-entropy-requirement), [private primes](private.md), [arithmetic projection](rootadic.md), [finite reduction](rootfinish.md) and [block inverse](../round15/blocks.md) | Analytic separation, real-grid estimates, and the recursive supplies. Only the elementary sieve in [Section 1](rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) of the separate budget is needed. |
| Typical rows at some fixed coefficient | Any power proof followed by the [old criterion](../round10/residues.md#result) | All new prime-transfer estimates |
| Explicit coefficient and stronger exceptional set | [Planar transfer](prime-colors.md) and [rough auxiliary counts](exceptions.md) after the explicit exponent | Zero-density results on Dirichlet functions |
| Near-quarter prime frequencies | [Products of prime offsets](prime-products.md) and the cited zero-density inputs | None of these frequency statements is needed for the preceding claims. |
| Mixed spectra | [Uniform](mixed.md) and [sparse](mixed-sparse.md) counts, with the [affine classification](../round16/profile.md) | All ordinary joint-row estimates |

### Specific failure modes examined internally

* **Dependence of the order on the cutoff.** In the saddle proof $c,\delta,\epsilon,\eta$ and the block length are fixed before taking a subsequence of colliding pairs. The order is obtained by compactness. In the arithmetic proof the starting order grows, $K$ is fixed, and the final 29 stages are fixed even as $L\to\infty$. The constants in the block inverse can be enormous. Treating its intervals as a fixed fraction of the scale is justified only with this order of limits.
* **Normalization before or after projection.** A collision along the moment curve describes exact output coefficients. We retain exact records in that descent, then pay for possible integer differences of the means. In contrast, the terminal simultaneous inverse acts on normalized records. Its hypotheses include one representative per input class.
* **Sharing a prime across factors.** Uniqueness in the [product proof](private.md#4-decoding-with-a-negligible-list-of-instructions) applies only at primes selected as private in both compared lists. The list is part of the encoding and the prime exponents are read from the common count. No supposition of full coprimality of the product is made. The prime-power projection lowers all preexisting orders while avoiding new jumps.
* **Choosing colors after observing a sample.** In the moment-curve graph the orientations are fixed before the shift is sampled. In the planar transfer we first take a joint mean over colors and integers, then select a coloring with large total weight and small average error. It is used for the entire prime interval.
* **Bias from shared divisors.** For small common product $g$ the second-moment main term is $g/\varphi(g)$ even under uniform unit residues. The subtraction in [the exceptional-set estimate](exceptions.md#3-the-second-moment-to-subtract) retains precisely this factor. On the diagonal of the two auxiliary counts the compatible shared modulus must also divide the difference of the main counts.
* **Genuine and artificial families.** The [grid construction](grid.md) obstructs a stronger statement about arbitrary products. Its corrections can be imposed through a chain of ordinary lifts, but it does not give an eligible word family. The prefix bound in its last section actually rules out the same small boxes on the original products. No assertion that the original unrestricted pair count is false follows.

## 3. Related literature

A targeted search of arXiv and journal pages checked the following points of comparison. It cannot establish priority or exclude a different formulation elsewhere.

* [Defant and Kravitz, *Stack-sorting for words*, Australasian Journal of Combinatorics 77 (2020), 51–68](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf) introduced the two operators and a method for computing preimage counts using generalized valid hook configurations. The [arXiv version](https://arxiv.org/abs/1809.09158) also describes the sortability questions. The row-size problem here varies the target while fixing one of its two counts. The iteration of lifts in these notes is an operation on target words. It does not mean iterating the sorting rule.
* [Campbell and Rampersad, *Subword enumeration up to stack-sorting equivalence*, DMTCS 28 (2026)](https://dmtcs.episciences.org/en/articles/18117) study complexity of factors of infinite words via the two operators, including the paperfolding and Thue–Morse words. Their parameter is the class count of subwords. The statistic considered here is the number of possible values of a fiber size.
* [Gan, Guo and Wang, *A restricted projection problem for fractal sets in ℝⁿ*](https://arxiv.org/abs/2211.09508) study Hausdorff dimension under projections to tangent spaces along a nondegenerate curve. [Johnsrude and Lin](https://arxiv.org/abs/2406.19473) study the corresponding setting over the $p$-adics and obtain explicit covering estimates. The finite estimates needed here concern quotienting an integer vector by one direction $(1,-s,\ldots,(-s)^k)$. The same integer shift must work on many inputs, with input-dependent congruences excluded and a loss summable over growing dimensions. The proofs here derive those estimates directly. No reduction from a dimension theorem or claim of a stronger general projection theorem is intended.
* The Vandermonde weighting of an ordered walk in the terminal proof is related to harmonic functions for walks constrained to chambers. See for example [Denisov, FitzGerald and Zhang](https://arxiv.org/abs/2510.22808) on walks in chambers of types C and D. Here the transitions change with the chosen sequence and have positive drift in reverse. The determinant normalization and survival estimate are proved from the transition kernels in [Section 4](order-saddle.md#4-independent-tests-at-the-saddle).
* The optional larger frequency range uses [Chen, Gupta and Li, Theorem 1.2, v2](https://arxiv.org/pdf/2507.08296v2#page=3), specifically the smooth-modulus estimate. The [version record](https://arxiv.org/abs/2507.08296) lists v2 dated 27 July 2026. The earlier [energy tests](../round16/energy.md) require additional estimates on the actual sets of offsets to reach the limiting quarter. A positive power of offsets alone at the exponent obtained here does not meet those tests.

## 4. Review status

These results were drafted and internally cross-checked with Codex and three agents in a shared working environment. The computational tests cover finite instances and some exact numerical certificates. The Lean audit covers the discrete implications identified in the [packet guide](README.md). Independent review of the proofs, verification of novelty, and a decision on preparing a manuscript are still needed.
