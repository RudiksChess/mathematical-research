# Round 17 under adversarial review

**Rudik Rompich · Round eighteen · internal audit**

We looked for failures in the [previous proof chains](../round17/review.md). No fatal error emerged in the steps examined. Each chain still requires independent review. The examples below distinguish failures of extensions from failures of the original statements.

| Candidate failure | Check and consequence |
|---|---|
| Early divisibility by two makes restoration impossible. | The [modular audit](analytic.md#3-adversarial-checks-on-the-modular-argument) separates the initial step from later chains and checks what can be conditioned on. The drift may be very small. It must stay fixed while the block length grows. |
| Signed terms in the analytic limit cancel all tests. | The [contour and determinant audit](analytic.md#4-signed-differences-and-the-contour) separates nonvanishing of a single limiting parent from separation of two histories and uniformity along a subsequence. No effective separating order follows. |
| The private prime can occur in another factor of the compared product. | The [decoding audit](arithmetic.md#6-audit-of-the-earlier-arithmetic-chain) checks that the same list of private primes is supplied in both encodings. Comparing products with unmatched lists would invalidate this step. |
| A projection proof quietly uses independence of points on a line. | The real argument is detailed below. For the prime-power version see the [arithmetic audit](arithmetic.md#6-audit-of-the-earlier-arithmetic-chain), including the integer slope error at growing order. |
| The auxiliary modulus shares a divisor with another auxiliary. | The [planar audit](transfer.md#5-iteration-and-audit-of-the-row-step) and [computations](transfer.txt) test compatibility. A single standard residue in the earlier proof is crucial. Multiple residues in the extension require a new argument. |
| Near equality for almost-primes would imply prime attainment. | The [weighted sieve](quarter.md) allows all positive contributions to come from two factors. The signed estimate in Section 3 would actually force primes. It remains a hypothesis. |

## Stress test of the real projection

Consider [the real proof, Sections 1–6](../round17/roots.md). For fixed $w,b$ the potentially dangerous step is charging an outgoing color to the first endpoint after conditioning on a common line. If the line were fixed before estimating that probability, even a single possible color could have conditional probability one.

Instead take $Z$ to be the flag, the shift, the line and the coarse cell. Draw the second endpoint independently from the conditional distribution given $Z$. The two endpoints are exchangeable given $Z$, and adding the second to $Z$ costs no conditional information about the first. On the far event in a light flag they land in distinct fine cells. The graph and its deletion order were formed using the original distribution at the fixed $w,b$. Thus after summing over $Z$ the far probability for that flag is at most twice the **unconditional** probability that the first endpoint has the sampled outgoing color. Conditional on just the first endpoint this last probability is at most $L^3\rho$ since the allowed colors are sampled uniformly. This works even when different inputs allow radically different sets of shifts. Orienting a new graph after observing the sampled color would break the estimate.

We checked three other potential boundary failures.

1. Even at the high group of indices the interpolating polynomial in the walk has degree $\min J+2m-1\le\max J$. Its extra monomial factor has modulus at least one on $[1,2)$. For each test node all but a nearest node in the other list are at least $\lambda/2$ away by separation within that list. Matching is used to bound the number of choices per coordinate. No ordering of the matched nodes is required.
2. The threshold crossings compare information at the **same point**. Applying the monotone comparisons for a positive slope difference forces the crossing levels for each group to lie within a band of width $2B$. Intersecting the two restrictions bounds the slope diameter by $4B/k$. At any slope the levels are spaced by $B/2$ so the bound of three includes endpoint equality. At the final level $b<-2kW-1$ all cell widths are smaller than one, even in the last coordinate at slope $2W$. At the starting level the grid is trivial. This justifies telescoping without a missing terminal term.
3. After the ordinary lift, multiply by $(z-1)/z^2$ before truncating the difference. Exact equality through order $k-1$ requires equality after the multiplication through order $k$. Substitution $z=\exp(v)$ then gives the raw moment direction $(1,-s,\ldots,(-s)^k)$. Normalized equality would allow a different integral translation. The proof carries exact records during this descent and charges the possible mean translations upon normalization. The condition $\gcd(H,D)=1$ also excludes a forced obstruction at primes dividing $H$ in the progression $D+sH$.

The conclusion controls a mean of **logarithms** of fiber sizes. As a diagnostic, one fiber of size $\lfloor N^{3/4}\rfloor$ and all remaining fibers singleton give mean log size $O(N^{-1/4}\log N)$ and about $N^{3/2}$ ordered coincidences. This illustrates why the entropy step alone cannot bound the unrestricted pair count. The [grid examples](../round17/grid.md) give a more structured obstruction on artificial polynomials. Neither example is a counterexample on the original products.

## Counterexamples to extensions and repairs

* With the enlarged alphabet, $K B_2 B_3=zB_6$ makes different choices identical before truncation. The [side-factor inverse](analytic.md#1-where-the-larger-alphabet-breaks-and-how-to-repair-it) enforces $d m_2m_3=0$. The earlier alphabet did not require this new extension.
* For the new multiple-offset transfer, crossed factors can give compatible hits without the expected matching. The finite test finds 18,864 failures without colors and 3,400 shared hits failing the standard-offset divisor test. The [revised proof](transfer.md#3-the-shared-auxiliary-divisor) fixes the roles of primes and averages the correct congruence. The counts concern arithmetic examples.
* Merely restricting the two sequences of a sieve convolution to squarefree indices allows their product to contain squares. The [sieve proof](quarter.md#2-weighted-lower-bound) imposes mutual coprimality and sums the error after removing a common divisor.
* Subtracting the uniform product count can absorb forced permutations. The [centered calculation](energy.md#5-an-unmatched-factor-test-for-any-order) explains the failed constant 684 at six. Its valid lower constant is 360 under the stated size assumption.

This audit covers proposed proofs and finite calculations. The earlier Lean file concerns nine discrete implications. It does not formalize the entropy arguments, analytic estimates, sieve or asymptotic conclusions.
