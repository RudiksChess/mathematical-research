# The sharp quarter for prime rows of joint stack-sorting fertility

Rudik Rompich · 15 December 2026 · [Zenodo preprint](https://doi.org/10.5281/zenodo.25266600)

[Paper](main.pdf) · [LaTeX](main.tex) · [Standalone source archive](arxiv-source.zip) · [Checks](verify.sh)

Fix $H(W)=p$ prime among target words with every letter occurring exactly twice. Let $\mathcal J_p$ be the set of tortoise preimage counts of such targets, and $M(p)$ its largest element. With $R(p)=(\log p)^2/\log\log p$, the paper proves
$$
 \limsup_{p\to\infty,\ p\ \mathrm{prime}}\frac{\log|\mathcal J_p|}{R(p)}
 =\limsup_{p\to\infty,\ p\ \mathrm{prime}}\frac{\log M(p)}{R(p)}=\frac14.
$$
For every sufficiently large $X$ there are at least $\sqrt X$ primes $p\in(X,2X)$ where the **same row** has both a large number of entries and large entries. In fact, for $t=\log p$ the logarithm of the number of exhibited entries and the minimum logarithm among them both have expansion
$$
 \frac{t^2}{4\log t}+(1+\log 2+o(1))\frac{t^2}{4(\log t)^2}.
$$
This is a limsup theorem. It makes no claim about attaining this scale for every prime or a density-one set of primes.

## Lean verification of the leading constant

The [unified Lean 4.35 proof](../../../formalizations/prime-quarter/full/Complete.lean) establishes both displayed limsup equalities with no hypotheses left. See the [proof guide and reproduction commands](../../../formalizations/prime-quarter/README.md). The formal argument uses an integer cutoff in the upper bound and a uniform estimate for primes in residue classes in the lower bound. Its scope is the leading constant. The secondary expansion and the stronger simultaneous dyadic bound remain written proofs.

## What changed

The [earlier conditional observation](../round8/extremes.md#what-is-still-missing) already identified the needed arithmetic input. The formal proof of the Dirichlet version of GRH, released in November 2026, supplies it. The [theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L9) and its [exact statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean#L10-L12) cover every positive modulus. We rely on this external theorem and the independent verification records of [Sutherland](https://math.mit.edu/~drew/shortgrh/) and [Rubinstein](https://mrubinst.github.io/grh-lean-compact-check/). The later unified build compiled the compact edition locally.

* **Sections 2–4.** A product of small primes fixes one reduced residue. The maximizing number of factors already leaves enough room below the square root to apply [Dudek, Grenié and Molteni, Theorem 1.2](https://arxiv.org/pdf/1606.08616v2#page=2). Large primes encode the independently varied factors, and removing factors of three recovers their multiset. See the [word calculation](offsets.md) and a [second progression estimate](primes.md) with a frequency refinement specific to the original formula.
* **Sections 5–6.** All tortoise lifts lie in the first spare hare node of count $p$. Below this node the sum of the shifts controls both prime repetition and available length. The [direct upper proof](upper-audit.md) works on the original word and uses only the ordinary prime number theorem as analytic input.
* **Section 7.** The [integer certificate](witness.py) verifies the primality and construction parameters for one 256-bit prime with at least $2^{2575}$ distinct values, each at least $2^{2820}$. This example is independent of the Dirichlet zero theorem. It illustrates the result at a single prime.

No asymptotic collision estimate, sieve parity conjecture, or recent inventory lower bound is needed. The short paper contains the word arguments and the full deduction from the cited analytic results. The preprint awaits independent mathematical review. OpenAI Codex and its agents assisted with the proofs, writing and checks. No priority, journal submission or acceptance is claimed.

## Reproduction

Run `bash verify.sh` here with Python 3.9 or newer and a TeX installation with pdfLaTeX. This compares [the forward stack and completion checks](offsets.txt), [interval and prime localization checks](upper.txt), and [explicit prime certificate](witness.txt) to the stored outputs. It compares the archived source byte for byte with `main.tex` and compiles it in an empty directory. To rebuild the PDF and archive after editing, use `python3 package.py --build`.

With internet access and curl, `bash verify.sh --sources` also checks the [SHA-256 hashes](sources.txt) and statement excerpts of the pinned source files and public audit logs. This checks provenance only. The published independent kernel replays are the evidence for the formal analytic input.
