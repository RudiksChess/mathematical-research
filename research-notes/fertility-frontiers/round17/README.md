# A fixed power of residues and the typical joint fertility row

**Rudik Rompich · Round seventeen · December 2026 · proposed proofs for review**

Let $H(w)$ and $T(w)$ be the hare and tortoise preimage counts of a target word $w$. For a positive integer $m$, write $\mathcal J_m$ for the different $T(w)$ attained when $H(w)=m$ and every letter occurs exactly twice. Put
$$
 R(X)=\frac{(\log X)^2}{\log\log X}
$$
using natural logarithms. The goal is to show how many large second counts can occur together, on the same row.

## Main result for review

For some absolute $b>0$ and every sufficiently large $X$, outside
$$
 O\!\left(X\exp(-b\sqrt{\log X\log\log X})\right)
$$
integers $m\le X$, the row $\mathcal J_m$ has at least $\exp(c R(X))$ **distinct values**, each at least $\exp(c R(X))$. The proposed estimates allow
$$
 c=8\cdot 10^{-15}.
$$
In particular this holds for almost all prime rows. The [previous denominator](../round16/logarithm.md) $\log(2+\log^*X)$ has disappeared. The coefficient is very small, and the argument gives no practical starting cutoff. The [upper coefficient on primes](../round8/upper.md#statement) is $1/4$. Attainment of that coefficient, even along an unbounded subsequence, remains open.

These are research notes developed with Codex and three agents. The [review guide](review.md) lists dependencies, comparisons with the literature and the limits of internal checking. These claims await independent mathematical review. No priority, publication or full formal verification is claimed.

## Where the constant comes from

Write $P=H+Du+\cdots$ for the hare cut series with $z=(1-u)^{-1}$. Count each distinct pair $(H,D\bmod H)$ with $(H,D)=1$ once, with weight $1/H$, on eligible words of multiplicity at most two. Let $W(y)$ be the total weight through $H\le y$, and $V(y)$ the weight when both cut series agree. The precise eligibility conditions are in [the fixed-order argument](power.md). A fixed positive power for either weight was the missing input to the [earlier typical-row criterion](../round10/residues.md#result).

1. **Product input.** [Private prime powers](private.md) recover polynomial factors from high-order records. Only a short list of prime divisors has to be supplied for each factor. The rest can be shared by several factors. The proof uses ordinary letters of [the finite law](power.md#1-the-entropy-requirement).
2. **Projection to fixed order.** For a common shift $s$, two records have the same next record precisely when the difference of their raw moments is parallel to $(1,-s,\ldots,(-s)^k)$. The [arithmetic projection](rootadic.md) uses three groups of coefficients and congruences modulo prime powers. It bounds the information lost while descending to a fixed order and restores coprimality along the way.
3. **Projection to one coefficient.** The [explicit calculation](rootfinish.md) uses 29 blocks starting at fixed order $400000000$, then a determinant comparison. It gives $V(y)-V(y/2)\ge y^{10^{-13}}$ at all sufficiently large cutoffs. The [single-step calculation](private.md#6-an-explicit-exponent-at-order-one) gives a weaker explicit exponent with fewer dependencies.
4. **Prime offsets.** Put $\beta_-=\liminf_{y\to\infty}\log(1+W(y))/\log y$. The [planar lattice argument](prime-colors.md) gives at least $z^\delta$ eligible unit offsets for all but $O(z\exp(-b'\sqrt{\log z\log\log z}))$ primes in $(z,2z]$, for each $\delta<\beta_-/3$ with $\delta>0$.
5. **Distinct values on a row.** The [centered second moment](exceptions.md) and prime multiset construction give every $0<c<\beta_-/12$ with the stated exceptional set. In step 4 choose $\delta$ strictly between $4c$ and $\beta_-/3$, and in step 5 choose $4c<\theta<\delta$. Since $\beta_-\ge10^{-13}$ the displayed choice of $c$ has strict slack. No estimate for the distribution of primes in variable arithmetic progressions enters these five steps.

## What happened to the collision problem?

The original [common-root condition](../round16/barrier.md#2-a-test-that-would-bypass-both-charges) counts pairs on which three count polynomials vanish together after subtraction. We bypass it for the main result. It is still an interesting stronger question.

* [Real-scale projections](roots.md) bound the mean logarithm of a fiber size on the actual product family at a broader range of shifts. [Section 7](roots.md#7-a-common-root-consequence-on-the-original-products) gives the resulting truncated pair count and quantifies what is discarded. The proof also gives a power by a separate route using [recursive products](rootbudget.md).
* [The grid example](grid.md) shows that an unrestricted version for arbitrary positive polynomials fails exponentially, even for products subjected to a prescribed sequence of lifts. [Section 6](grid.md#6-why-the-same-grid-cannot-be-extracted-from-the-actual-products) shows why no thinning of the actual recursive products can give that example. It also excludes all collisions where the two unshared subproducts both have count at most $J^{1-\epsilon}$, at the original shift scale $J$.
* [Analytic separation](separation.md) uses a large initial shift and a short common ending. The [terminal integral](order-saddle.md) would force two analytic expressions to coincide at a collision of growing order. Continuing them across a common contour would give an entire function vanishing at infinity, contradicting recovery of the last different letter. With [modular survival](survival.md), this gives [a separate proof](power.md) of fixed-power growth and recovers the restricted history exponent as the supremum over fixed Taylor orders. This does not prove injectivity for arbitrary orderings at a prescribed small order.

## Other research lines

| Question | Progress | Remaining issue |
|---|---|---|
| Is normalized order two rigid? | [Two against three](rigid.md) gives $O(Y^{1/4+o(1)})$ possible matches through count $Y$ when the short side starts ordinary. For a doubled start there are new divisibility restrictions. | Exclude matches at arbitrary depth, including two doubled starts. |
| How often can a prime row approach the quarter? | [Products of offsets](prime-products.md) improve the frequency estimate for fixed coefficients below $35/144$, or $221/900$ using the cited preprint. [The two-lift transfer](prime-transfer.md) and [prime auxiliary argument](prime-typical.md) give alternative bounds. | The limiting coefficient would require a stronger argument for the actual offsets or the primes they reach. |
| How dense are rows when only the largest letter changes rule? | [Uniform multiplicities](mixed.md) give $2J_n/(n k!)$ up to exponentially small relative error for each fixed first count $n$. The first-row formula $2/k!$ first fails at six. [Sparse menus](mixed-sparse.md) have an exact leading coefficient and a stabilization test. | This model differs from the ordinary hare and tortoise pair. The estimate takes the density limit before increasing multiplicity. |

## Reproducibility

Run `bash verify.sh` here with Python 3.9 or newer. Run `bash verify.sh --lean` to include Lean 4.29.0 via Elan. The [runner](verify.sh) compares twelve Python programs against their stored results. The most important numerical certificates for the explicit exponent are the [law inequalities](laws.txt) and the [29 exact rational updates](rootfinish.txt).

* [Terminal operators](order-saddle.txt) check 292 minor comparisons, 192 determinant identities and 405 signed coefficient identities.
* [Real projections](roots.txt), [prime-power projections](rootadic.txt), [factor recovery](private.txt) and [artificial grids](grid.txt) test the moment line, walks, threshold crossings, prime-order descent, resultants, root lifting, and CRT digit corrections.
* [Prime lifts](prime-check.txt) and [lattice estimates](prime-colors.txt) include exact model second moments. [Rigidity](rigid.txt) includes 132,729 exceptional-family tests with no equal variances. [Mixed](mixed.txt) and [sparse](mixed-sparse.txt) tests include exact rational counts and algebraic controls.
* [Projection.lean](Projection.lean) and the [axiom audit](verify-lean.sh) check nine discrete results, including both crossing inequalities, the shifted derivative test, a determinant divisor and modular-order restoration. They do not formalize the entropy bound, complex analysis, sieves, asymptotic conclusions or word constructions.
