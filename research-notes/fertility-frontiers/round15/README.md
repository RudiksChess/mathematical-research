# Collisions and the remaining loss in typical rows

**Rudik Rompich · Round fifteen · research notes for review**

These are proposed proofs developed with Codex and three agents. They have undergone internal review and the checks below. There is no claim of external review, priority, submission or publication.

[Defant and Kravitz](https://arxiv.org/abs/1809.09158) introduced hare and tortoise on words. Write $H,T$ for their preimage counts. The double-occurrence row $\mathcal J_m$ consists of possible $T$ when $H=m$ and every letter occurs twice. The question here is how many different large values occur together in a typical row.

## Main result to check

Put $n=\log^* X$, $R(X)=(\log X)^2/\log\log X$. The [main proof](subpower.md) proposes that for every fixed $\epsilon,B>0$, outside $O_{\epsilon,B}(X/(\log X)^B)$ integers $m\le X$, at least
$$
 \exp\!\left(c_{\epsilon,B}\frac{R(X)}{n^\epsilon}\right)
$$
distinct values occur in $\mathcal J_m$, each at least this large. This includes almost all prime rows. The stronger explicit denominator is
$$
 E_A(n)=\exp\!\big(A(1+\log\log(n+3))^2\big),\qquad A>1/(2\log 2).
$$
It tends to infinity more slowly than any positive power of $n$. This is an asymptotic improvement over [round twelve](../round12/typical.md), whose denominator was $2^n$. The constants and thresholds give no practical numerical comparison at moderate cutoffs.

A polynomial $P(z)$ records the two cut series when they coincide, $H=P(1)$, $D=P'(1)$. A normalized record of order $k$ keeps its Taylor expansion at one through degree $k$, up to multiplication by $z^h$ for integral $h$. At order one this means $(H,D\bmod H)$. The [unit inventory](../round14/growth.md) $W(y)$ assigns weight $1/H$ to each distinct usable order-one record with $\gcd(H,D)=1$ through count $y$. The proof gives $\log W(y)\gg_A\log y/E_A(\log^* y)$ at all sufficiently large cutoffs.

## What changed in the collision argument?

1. [Recursive products](products.md) keep extra coefficients while multiplying records. At log mass $U$ they achieve log count $O(U)$ at order $C_0\log^*U$. This is where coprimality and recovering individual factors matter.
2. [Block recovery](blocks.md), [several scales](matrix.md) and [positions](positions.md) recover all shifts except possibly the first from a collision. Working back from the same exact terminal equality at each step keeps the moment errors under control.
3. [Counting active positions](dense.md) compares the intermediate counts. A sparse set of differences contradicts integrality. A sufficiently dense suffix determines many of its shifts once the other choices are fixed. Their small combined weight pays for the competing inputs. This controls collisions on these specially chosen intervals.
4. [The iteration](subpower.md) reduces order $k$ to $\lceil32\sqrt{k}\rceil$ at log size cost $O(\log k)$ times the previous bound. A bounded-order projection and the previous second moment finish the proof.

Intermediate proofs with weaker bounds isolate dependencies. [Single steps](products.md#4-projecting-the-remaining-coefficients) give $\exp(O(\sqrt n))$, [one block at a time](terminal.md) gives $n^{1.38848\ldots}$, and [recovering all counts](linear.md) gives $n$ without the active-position argument.

## Other lines

| Question | Proposed advance |
|---|---|
| How many records survive at higher orders? | [Growth](growth.md) gives at least $Y^{1+\delta}$ different coprime records in every large dyadic interval at order $O(\log^*Y)$. For restricted histories the exact exponent $\alpha$ survives at order $O(\log^2Y)$. |
| Can a fixed prefix have many continuations? | [Reconstruction](rigidity.md) gives at most $d+1$ continuations of length $d$ at normalized order $5d^2-2d+3$. Ordinary continuations after a nonempty prefix are unique at order $d$. |
| What about random orderings of a fixed alphabet? | [Crossings and concentration](swaps.md) give a uniform $O(n^{-3})$ bound for a specified $(H,D\bmod H)$ in the mixed two-block model of length $n$. The [exponential target](../round14/orders.md) is still open. |
| How often do prime rows reach a fixed coefficient? | [Prime frequency](quarter.md) improves both the number of qualifying primes and the height and cardinality required on each. Its classical range is $0<c<35/144$, extending to $c<221/900$ using the cited smooth-modulus estimate. |
| What happens with a reversed maximum and common lower hare rules? | [Arithmetic spectra](profile.md) give exact leading terms with single or doubled lower letters, and growth exponent $\min(M,k-1)/(k-1)$ for top multiplicity $k$ and allowed lower multiplicities of supremum $M\ge2$. [The density application](growth.md#4-at-order-one-and-in-the-mixed-rows) uses the new inventory estimate. |

## What would close the gap?

A fixed positive exponent for $W$ would remove the loss via [the existing criterion](../round10/residues.md). We still have no such exponent, no general three-coefficient rigidity theorem, and no unconditional proof of the limiting quarter. The prime frequency result and the typical-row result have distinct quantifiers.

The [scale limitation](dense.md#8-a-limitation-of-the-two-estimates) identifies a concrete next test. For a prescribed pair of starting records, estimate paths where many earlier count differences are nonzero and the last several are zero. This would use the extra vanishing at the start of the zero run. A different route is to improve the random ordering bound from polynomial to exponential at fixed order.

## Reproducing the checks

From this directory run `bash verify.sh` with Python 3.9 or newer. Add `--lean` with Elan and Lean 4.29.0 installed. The [runner](verify.sh) compares deterministic output with the stored reports.

* [Products](products.txt) and [matrices](matrix.txt) test cumulant decoding, moment expansions, scale bounds and small normalized records.
* [Dense suffixes](dense.txt) and an [independent implementation](dense_check.txt) test combinatorial patterns, signed identities and paired matrices. The latter includes 32,805 suffix identities and 5,720 square matrices.
* [Reconstruction](rigidity.txt) and [mixed rows](profile.txt) check sign constraints and explicit words.
* [Dense.lean](Dense.lean) proves five discrete statements on choosing the first eligible suffix, row capacity, the sparse or dense split and recovery from cumulative sums. The [axiom audit](verify-lean.sh) checks all five. Interpolation, the sieve, the iteration and analytic prime estimates are written proofs outside that formalization.
