# Extremal and typical joint fertility

Research notes for Rudik Rompich, December 2026. These are proposed proofs for review, developed with Codex following Neon's referee report on the [prime-row draft](../../../publications/prime-rows/main.tex). No new Lean verification, external review or publication priority is claimed.

For a target word $w$, let $H(w)$ and $T(w)$ count its hare and tortoise preimages. A double-occurrence word contains each of its letters twice. Let $\mathcal J_n$ contain every $T(w)$ on these words with $H(w)=n$. A prime row is finite, with maximum $M(p)$. Write $R(x)=(\log x)^2/\log\log x$ with natural logs.

## Main questions

| Question | Proposed progress | What remains |
|---|---|---|
| How fast can prime rows grow? | [Upper bound](upper.md) and [prime construction](extremes.md) place the limsups of both logarithms divided by $R(p)$ in $[221/900,1/4]$. The lower estimate uses a recent preprint. | Prove or disprove equality unconditionally. A limsup does not imply a typical value. |
| How large is a typical row? | [Second moment](typical.md) gives $\log\lvert\mathcal J_p\rvert\gg(\log p)^{3/2}/\sqrt{\log\log p}$ for almost every prime. | Determine the normal order or prove a smaller upper bound for typical primes. |
| Which words could attain the upper constant? | [Stability](stability.md) forces a specific adjacent maximum, a prime count and a size constraint at almost all the selected subwords. | Determine whether these local constraints force global residue conditions. |
| How much is caused by repeated prime factors? | [Binary cuts](multiplicity.md) give an exact family of limsups $1/(4(1-\theta))$. The squarefree case gives $1/4$. | [Almost-prime extension](almost-primes.md) isolates a quantitative sieve input and flags a printed estimate needing repair. |

The binary cut problem fixes the sum $D_H(U)$ of products of hare counts over all cuts of $U$ into two consecutive parts, allowing empty parts. The associated finite set $\mathcal B_n$ embeds in the full row by [completion](construction.md). The full composite rows are infinite. The upper argument uses an additional reduction for primes, so no identification of the two sets is needed.

## Review sequence and sources

1. Check the [common construction](construction.md) and [typical rows](typical.md) together. The latter uses the prime number theorem, elementary inclusion-exclusion and CRT. It can be read independently of the new upper proof and the analytic preprint.
2. Check the [upper argument](upper.md) against Lemmas 3–6 and Proposition 7 of the earlier paper. In particular scrutinize the boundary case in the interval lemma, then the virtual parent in the length estimate. The [stability deduction](stability.md) uses the second coefficient at real spare parents.
3. Review the [elementary repeated-factor construction](multiplicity.md). This gives sharp examples for the valuation bound without using any difficult prime-in-progression estimates.
4. Audit the [prime argument](extremes.md). Its key combination is [Klurman–Mangerel–Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) to avoid bad conductors and the smooth clause of [Chen–Gupta–Li v2, Corollary 1.4](https://arxiv.org/pdf/2507.08296v2#page=4). The fallback via [Chang, Corollary 11](https://arxiv.org/pdf/1201.0299#page=39) uses neither. The [two-prime-factor note](almost-primes.md) is a separate route and no other proof depends on it.

The individual fertility question appears in [Defant–Kravitz, Question 5.4](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf#page=15). For background and attribution see the [earlier literature audit](../round7/literature.md). The earlier [growth argument](../round5/heights.md) gave an unspecified subsequence constant and every fixed polynomial on a density-one set of primes. Searches for joint fertility, hare and tortoise prime rows did not locate a directly matching asymptotic theorem. This was a targeted source check and cannot establish novelty.

## Reproduction

Run **bash verify.sh** from this directory using Python 3.9 or later. Keep the earlier rounds in their relative locations.

- [Interval checks](checks.py) and [results](checks.txt) enumerate all 425,062 normalized words of lengths one through eight with multiplicity at most two, and test 38,193 spare nodes on words with both counts positive. They also retain the two referee examples and small pop-stack comparisons.
- [Tree checks](tree.py) and [results](tree.txt) test the five local formulas through degree six against direct weak cuts on 18,355 hare-positive words. They also test shifted coefficients, eight prime valuations, the unit length bounds, and lift accounting for each possible length cutoff. The 19,668 adjacency checks include repeated appearances across cutoffs.
- [Arithmetic checks](arithmetic.py) and [results](arithmetic.txt) test composite and repeated factors on actual words, exercise 570 congruence events on 114 tuples with only 60 products, compare 162,165 pairs with CRT, and check squarefree residuals. The small tuples use the required separation inequalities without the asymptotic size parameters.
- [Sieve replay](sieve.py) and [values](sieve.txt) recompute the numerical bracket in a cited proof with successively finer meshes. This is a floating-point diagnostic.

These are finite tests. They do not verify analytic asymptotics or substitute for checking the proofs.
