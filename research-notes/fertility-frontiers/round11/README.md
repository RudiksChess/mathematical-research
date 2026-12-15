# Coprimality and collisions in joint fertility

Round eleven of the research notes for Rudik Rompich. These are proposed proofs for review, developed with Codex and three agents. The [finite inequalities](lean.md) have been checked in Lean. The asymptotic arguments are written mathematics.

## What changed

In the [restricted family](../round10/testable.md), let $P(y)$ count construction histories with hare count $H\le y$. Let $U(y)$ keep those with $\gcd(H,D)=1$, where $D$ is the hare binary cut sum. A collision is a pair of different surviving histories with the same $(H,D\bmod H)$. Write $C(y)$ for their number.

| Question | Proposed result | Open part |
|---|---|---|
| Are there enough coprime paths? | $U(y)\ge y^{287/250-o(1)}$ in the restricted family. | A positive fraction $U(y)\gg P(y)$ remains unproved and is no longer needed for the reduction. |
| Are collisions at most linear? | $C(y)\ge(1/4+108/(185\cdot4899))y-O(1)$. At depth at most two the count is $y/4+O(y^{3/4+o(1)})$. | No all-depth upper bound of the requested order. |
| Can we avoid counting every collision? | It suffices to bound a particular subset of persistent pairs by $O(y^\gamma)$ for any fixed $\gamma<1.296$. Alternatively, enough distinct initial coefficients at any fixed order suffice. | A uniform bound on these coincidences at arbitrary depth is missing. |
| What if additional side factors are allowed? | At least order $y^{61/40}$ distinct **coprime polynomials**. Classical estimates give at least $X^{39/32-o(1)}$ polynomials with prime $H\in(X,2X]$. | Different polynomials can give the same residue pair. |
| What is the impact on prime rows? | Growth of the weighted residue count transfers to many prime counts via two lifts. | The loss on typical rows and the unconditional quarter are still open. |

The prior proposed bracket for the normalized prime-row limsups remains $[221/900,1/4]$ with the [analytic preprint cited in round nine](../round9/analytic.md). Neither the new polynomial exponents nor the experiments are estimates of the quarter constant.

## How to read the proofs

1. [Restricted survival](sieve.md) uses polynomial reversal modulo a prime. A long run of vanishing coefficients forces sums of previously random shifts. Bounding chains of such runs permits a short final sequence that restores coprimality. Section 8 gives a separate transfer to prime counts.
2. [Collisions](collisions.md) derives a divisor test for arbitrary prefixes, the shallow asymptotic, and an exact criterion for interchanging two adjacent modes.
3. [Projection to fewer coefficients](projection.md) proves the smaller collision criterion. One extra coefficient turns a matching pair into a more restrictive quartic equation. [Lean](Collision.lean) verifies two finite counting inequalities and the arithmetic of the two-parent test. See the [scope and assumptions](lean.md).
4. [Survival with side factors](survival.md) treats extra zeros introduced by the multipliers. [The larger family](bonus.md) uses roots inside the unit disk to decode more types of factors. These steps raise the exponent for full polynomials.
5. [Prime transfer](prime-transfer.md) gives an elementary reduction using Maynard's theorem, then a stronger two-lift estimate. It requires information on distinct records. It addresses how much of an input power would survive the restriction to primes.

## What the larger experiment says

The [first census](classify.csv) splits pairs through 131,072 according to whether the cross determinant vanishes. The [second census](jets.txt) checks through 524,288. Of 268,192,096 paths, 141,419,884 are coprime. They have 283,698 colliding pairs. All of those pairs separate upon including
$$
 N=2HE-D(D+H),\qquad E=[u^2]G^H.
$$
The enumeration covers the restricted family only. The zero observed for equal triples $(H,D\bmod H,N)$ is a finite observation.

**Next target.** Bound the number of equal-triple pairs of coprime restricted paths by $O(y^\gamma)$ for some $\gamma<1.296$. It would even suffice to do so on the subfamily counted in [the survival argument](sieve.md). Indeed with $U=y^{1.148-o(1)}$ paths and $B$ equal-triple pairs, Cauchy gives at least $U^2/(U+2B)$ distinct triples. A superlinear power then gives a positive power of the weighted residue count by [the projection lemma](projection.md), which would remove the iterated-logarithm loss via [round ten](../round10/residues.md). The quartic test bounds hits for fixed parent pairs. Summation across parent pairs is the difficult step.

## Reproducibility

Run `bash verify.sh` with Python 3.9+ and Clang supporting unsigned 128-bit integers and unsigned-overflow instrumentation. The script checks five Python outputs, reruns both C++ enumerations and compares all 13 earlier census checkpoints. The larger enumeration needs roughly 1–2 GB of memory. Run `bash verify.sh --lean` for the full suite with the [pinned Lean dependencies](lean.md#reproduction). Arithmetic certificates use rational or integer calculations. The finite experiments cannot certify asymptotic bounds.
