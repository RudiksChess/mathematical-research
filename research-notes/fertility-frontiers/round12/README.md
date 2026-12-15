# Local rigidity and the size of a typical row

Round twelve of Rudik Rompich's joint fertility research notes, developed with Codex and three agents. These are proposed proofs for review. The [Lean guide](lean.md) specifies which finite statements have been checked formally.

## What can the first three coefficients determine?

For a [restricted history](../round10/testable.md) write $G=H+Du+Eu^2+\cdots$, $N=2HE-D(D+H)$. The conjecture asks whether the triple $(H,D\bmod H,N)$ distinguishes all histories with $\gcd(H,D)=1$. The first three results below also apply without coprimality.

* [Depth two](rigidity.md). The pair $(H,N)$ alone distinguishes all histories of one or two operations from each other. The proof reduces to [170,057 finite cases](rigidity.txt). A one-step history is distinguished from every deeper competitor.
* [Arbitrary common prefix](local.md). The triple determines any continuation of length at most two among such continuations. After the longest common prefix a counterexample must have at least two steps remaining on **both** sides and at least three on one. If the prefix is nonempty and one side has two steps, the longer side must begin with a smaller shift. The [sign certificate](local.py) covers unbounded shifts.
* [Recovering the parent](inverse.md). Comparing two parents of counts at most $x$ with exponent widths at most $R$, the triple recovers the parent count and the padded input through degree three once both ratios of child to parent count are at least $100\max(R^2,Rx^{1/3})$. Higher orders have a related bound. This gives a shorter projection for small-degree inputs.
* [Formal checks](lean.md). Lean verifies normalization at any order, a determinant and divisor test, recovery and descent, construction on both sorting maps, and the quartic identity. The doubled-mode identity assumes the coefficient updates. The global conjecture remains open.

## Why the recursion matters

Use $t=\log X$, $l=\log t$, $R(X)=t^2/l$ and $K(X)=2^{\log^* X}$ with natural logarithms. For prime $p$, $\mathcal J_p$ is the set of tortoise counts at hare count $p$ among double-occurrence words and $M(p)$ is its maximum. Write $E_p$ for the original [single-level formula](../round9/analytic.md), including composite labels.

| For typical primes in $(X,2X]$ | Log number of distinct values | Log maximum |
|---|---|---|
| [Original formula](frequency.md#5-the-typical-size-of-the-original-formula) | $\asymp_B t^{3/2}/\sqrt l$ | $\asymp_B t^{3/2}/\sqrt l$ |
| [Recursive construction inside the full row](typical.md) | $\gg_B R(X)/K(X)$ | $\gg_B R(X)/K(X)$ |

The exceptional count is $O_B(X/t^B)$ for each fixed $B>0$. The recursive lower bound exceeds the single-level upper bound by a factor tending to infinity. It improves the unspecified exponential in [round nine](../round9/recursive.md). The remaining factor $K(X)$ diverges.

[Prime-row frequency](frequency.md) also gives at least $X^{1-\rho(c)+\kappa_c/K(X)}$ primes in the interval with both log quantities at least $cR(p)$, where $\rho(c)=(1-\sqrt{1-4c})/2$ and $\kappa_c>0$. This holds for each fixed $0<c<35/144$ with classical estimates, extending to $c<221/900$ with [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3). The improvement concerns how often large rows occur. The proposed limsup bracket using that preprint remains $[221/900,1/4]$.

## Next questions

1. Compare two steps against three with a strictly smaller initial shift on the longer side after a nonempty common prefix. The larger penultimate count is less than $\sqrt{12}$ times the smaller. Can the third and fourth centered moments rule out the remaining configurations?
2. For the [coprime paths constructed in round eleven](../round11/sieve.md), it suffices to prove $O(y^\gamma)$ matching triple pairs for some $\gamma<1.296$. The [projection argument](../round11/projection.md) would then give a positive power of the weighted residue count and remove the loss. Local rigidity eliminates some pairs, with no sufficient bound yet on the sum over all prefixes.
3. An alternative is to reduce the cost of counting all pairs in [the recursive lift](typical.md#3-lifting-with-controlled-collisions). Product residues recover individual variances only modulo one. The [inverse theorem](inverse.md#why-a-product-needs-another-argument) uses exact variance. Quantify the possible joint integer parts before applying that theorem to products.

## Reproduction

Run `bash verify.sh` here with Python 3.9+ to regenerate and compare four outputs. The checks cover the depth-two reduction, rational polynomial signs, determinant and multiplicity calculations, signed moments and composite-label recovery. Use `bash verify.sh --lean` to include a clean build from the [two pinned dependencies](lean.md#reproduction) with 28 axiom checks. The finite tests do not establish asymptotic estimates.
