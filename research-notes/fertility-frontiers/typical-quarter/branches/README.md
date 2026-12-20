# Large side branches and the typical quarter

**Rudik Rompich · 19 December 2026 · research drafts prepared with OpenAI Codex**

The [typical-quarter conjecture](../README.md) remains open. The strongest new evidence for branching is constructive. At one 86-digit prime we obtain 53,248 nonzero offsets with a common prefix count above $p^{17/18}$. A second result limits the usefulness of repeating such constructions. In a family approaching the conjectured growth rate, large portions of the word must generate sufficiently many genuinely different cut series.

## What the results say

For the two stack-sorting maps, $H,T$ count preimages of the same target word. In the typical question every letter of a completed target occurs twice. Write $\mathcal J_n$ for the possible tortoise counts at $H=n$. The conjecture predicts coefficient $1/4$ for both $\log|\mathcal J_p|$ and $\log\max\mathcal J_p$ on the scale $(\log p)^2/\log\log p$ for a density-one set of primes. The earlier [Lean theorem](../../../../formalizations/prime-quarter/full/RESULTS.md) establishes the corresponding upper limits.

For a prefix with positive counts and multiplicities at most two, collect its first three weak hare cut coefficients $h,d,e$. At $d=p$ prime, record the nonzero residue $e\bmod p$ in $S_p$. The [transfer and inverse arguments](../README.md#what-would-decide-the-question) lead to the target
$$
 U(y)=\sum_{p\le y}|S_p|/p=y^{1-o(1)}.
$$
Multiple offsets at a prime measure one part of this problem. We also need enough primes carrying sufficiently large sets.

| Line | Proposed advance | Evidence and remaining issue |
|---|---|---|
| [Unrestricted branching](inventory.md) | Raise the necessary prefix threshold from $5/6$ to $11/13$. Bound the contribution of disjoint families of large subtrees at arbitrary depths. | Exact finite inequalities with 150,349 codes and an independent small catalogue of 832. Uses the earlier structural coding and balance proofs. |
| [Large branches and typical rows](typical.md) | Decode 5,212 additional donor types. Combine independent large inputs at every level of a balanced tree. Proposed typical coefficient **0.01577**, previously 0.01426. | The full-polynomial injection is separate from the conditional descent to residues. The latter inherits the modular stopping, projection, prime distribution and transfer arguments. |
| [Independent choices of offsets](cube.md) | Twelve binary choices and thirteen translates at one prime. For every fixed depth, arbitrary fixed numbers of independent branches at infinitely many primes. Conditionally, entire disjoint cubes survive placement at the same proposed mass exponent $0.063087$. | The explicit prime is certified by integer arithmetic. The [Lean lemmas](Cube.lean) prove arithmetic recovery given the hypotheses. The infinite construction gives no large-prefix guarantee at those primes. |
| [Six-position Fourier test](frequencies.md) | Move the prefix scale to $X^{0.8484}$. Sum over shared primes and remove three short determinant ranges. | The signed estimate for disjoint pairs and larger determinants remains open. The sparse family alone has insufficient mass. |
| [Degree-five cover](cover.md) | Extend the polynomial lower bound to all sufficiently large indices free of prime divisors through 31, previously 47. | The gain concerns composite indices. The proof uses the earlier base scan, word construction and product estimate. |
| [Intermediate stack capacity](middle.md) | At fixed tortoise count one, obtain at least $\exp(c\sqrt{\log h\,\log\log\log h}/\log\log h)$ distinct middle counts along a sequence of common hare counts $h$. | Uses words of multiplicity three. Check the shared-letter construction and the final modular separation before publication. |
| [Growing multiplicity](sieve.md) | Extend the two-factor range to $0.09010$ and locate a zero of the current limiting margin below $0.09012$. | The sieve includes semiprimes. This is a limit on the specific choice of weight and levels. |

## What to test next

1. **Count before projecting.** At prime scale $X$, suppose a proposed family has $h\ll X^\beta$. Mark disjoint spare subtrees drawn from a fixed collection with at most $H^{s_0+o(1)}$ series per dyadic count interval. Let their count product be $\gg X^\gamma$ after the fixed cutoff of the [discount lemma](inventory.md#4-charging-large-side-branches-inside-arbitrary-trees). For $0\le\gamma<\beta\le1$ and $0<s_0<24/11$, a family carrying mass $X^{1-o(1)}$ must satisfy
$$
 (13/11)\beta-(24/11-s_0)\gamma>1 .
$$
At $\beta=1$ this rules out a contribution of $X^{2/13}$ or larger to the count product from the fixed two-choice donors of Section 1 of the cube note. At $\beta=0.8484$ the analogous exponent is only $0.8484-11/13\approx0.002246$. The bound depends on the collection being fixed. Changing the donor alphabet with $X$ requires uniform control of its summable tail.

2. **Test the first three coefficients.** At $h\asymp X^\beta$ the [unit-root test](../../../../literature/where-to-go-next.md) requires at least $X^{1+\beta-o(1)}$ distinct pairs $(h,2he-d(d+h))$ in a block carrying this much mass. At $\beta=0.8484$ this means about $H^{2.179}$ keys at scale $H=X^\beta$. In contrast, the lower bound $53/34$ for the exponential growth of full polynomials in the balanced construction is about $1.559$. These are different counts. The latter lower bound provides neither the needed supply nor an impossibility proof.
3. **Target the first unresolved implication.** Find a family of independent large branches with a provable lower bound on distinct normalized records after a join and short lift. Start by measuring how often different balanced inputs give the same first three coefficients, keeping all attainable derivative residues and minimum admissible shifts. Only then test prime hits and their second moment. A separate, more self-contained publication candidate is the $T=1$ intermediate-capacity theorem.

## Verification

Run from this directory in a full checkout with Python 3.9+, a C++17 compiler, and the repository's Lean environment for the optional checks.

    bash verify.sh
    bash verify.sh --lean --cover

The [driver](verify.sh) compares outputs with the committed transcripts. The [core verification log](verification.txt), [Lean axiom report](lean.txt) and [cover audit](cover-audit.txt) record the separate checks. Allow several minutes and around a GiB of memory for the cover. The independent base calculation has separate instructions in the [cover note](cover.md#checks-and-limits). The mathematical drafts have not been independently refereed or fully formalized.
