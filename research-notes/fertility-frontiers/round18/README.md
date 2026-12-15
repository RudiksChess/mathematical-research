# Can the prime row reach a quarter?

**Rudik Rompich · Round eighteen · December 2026 · proposed proofs for review**

**Later update.** The [prime-quarter paper](../quarter/README.md) supplies a separate proof using the Dirichlet zero theorem. The open status below describes the end of Round 18.

For a target word $w$, let $H(w)$ and $T(w)$ count hare and tortoise preimages. Write $\mathcal J_m$ for all distinct $T(w)$ at $H(w)=m$ when every letter occurs exactly twice. The [binary construction](../round8/construction.md) gives a subset $\mathcal B_m\subseteq\mathcal J_m$. Put $R(X)=(\log X)^2/\log\log X$ with natural logarithms.

The goal was to try to break the [Round 17 proofs](../round17/README.md) and to reach the [upper coefficient $1/4$ on prime rows](../round8/upper.md) for log cardinality and log height simultaneously. **Prime attainment remains open.** Our [audit](audit.md) details the checks and failed extensions. These are research notes developed with Codex and three agents. All proposed arguments need independent review. No priority, full formal verification or publication is claimed.

## Main results for review

Each construction supplies at least $\exp(L)$ distinct values, each at least $\exp(L)$.

| Rows | Proposed $L$ | Limitation |
|---|---|---|
| Almost every integer $m\le X$, including almost all primes | [Typical bound](rows.md) of $1.36\cdot10^{-6}R(X)$ | Asymptotic, with no practical cutoff |
| At least $X^{1/2-o(1)}$ squarefree $m\in(X,2X)$, each prime or a product of two primes greater than $X^{1/5}$ | [Sharp bound](quarter.md) of $(1/4-o(1))R(m)$ in $\mathcal B_m$ | The entire set could consist of semiprimes. The restriction to the binary subset matters on composites. |
| Primes on an unbounded sequence of intervals, assuming the [centered product test](energy.md) | $(1/4-o(1))R(m)$ | The required collision estimate at arbitrarily large scales is unproved. |

The first exceptional set has size $O(X\exp(-b\sqrt{\log X\log\log X}))$ for some $b>0$. The proposed coefficient increases from $8\cdot10^{-15}$ by a factor of 170 million. It is still smaller than the prime upper coefficient by a factor of about 184,000. These ratios give no estimate of the thresholds of validity.

## Proof guide

1. **Large families of histories.** The [new finite laws](analytic.md) give exponents $33/25$ for common cut series and $57/40$ with both lift modes at a sufficiently large fixed order. The direct analytic route uses the terminal saddle argument. The numerical row result only uses the laws, decoding, prime-order survival and the [private prime construction](../round17/private.md) from this part of the argument.
2. **From high order to offsets.** Count distinct unit pairs $(H,D\bmod H)$ with weight $1/H$, where $D$ is the first cut derivative. Use the [inventory conventions](../round17/power.md) for the full weight $W$ and common-series weight $V$. A [projection using consecutive pairs of coordinates](arithmetic.md) gives $W(y)-W(y/2)\ge y^{6.5\cdot10^{-6}}$ and $V(y)-V(y/2)\ge y^{2.7\cdot10^{-6}}$. The earlier law alone gives exponent $1.9\cdot10^{-6}$ for $V$ in this argument.
3. **From offsets to typical rows.** For the largest stated coefficient, [select the penultimate shifts](rows.md#2-selecting-the-last-shift-before-the-prime-lift) to exclude bad conductors. Count prime hits directly before merging. Their total reciprocal mass suffices by the [sparse variant](rows.md#1-a-possibly-sparse-pool) of the centered second moment. This route uses classical zero-density estimates. The [rough auxiliary argument](transfer.md) is an alternative when a supply on almost every prime is desired. It improves the exponent available from an arbitrary inventory without using zero-density estimates.
4. **Two routes to the sharp coefficient.** The [weighted sieve](quarter.md) has a signed Liouville test for removing the two-factor contribution. The independent [product test](energy.md) first separates exact conductors and then uses the excess over uniform product collisions. Its sharper version uses [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3). Both sufficient conditions for prime attainment remain open.

## Prime experiment

For a prime $p$, choose a nonempty set of [eligible offsets](../round14/quarter.md). Let $P_r$ be the probability of equality modulo $p$ of two independent ordered products of $r$ uniform elements of this set. Put $E_r=(p-1)P_r-1$. The table shows how many primes passed each [exact finite test](energy.txt) among all 1,728 primes in $(1024,16384]$. There is no asymptotic slack in this table.

| Family | $E_4\le p^{-3/65}$ | $E_6\le p^{-27/65}$ | $E_4\le p^{-1/5}$ | $E_6\le p^{-3/5}$ |
|---|---:|---:|---:|---:|
| Ordinary lifts without side factors | 9 | 4 | 0 | 0 |
| Both modes with side factors | 1,728 | 1,728 | 1,728 | 1,728 |

The smaller family lacks the necessary asymptotic support even if both modes are allowed, by the [restricted-history bound](energy.md#4-a-barrier-for-the-smaller-family). The enlarged family offers a concrete next target. Prove $E_6\le p^{-27/65+o(1)}$ on $y^{1-o(1)}$ primes in $(y,2y]$ for arbitrarily large $y$, or find a persistent obstruction. First one must obtain at least $p^{46/195-o(1)}$ **different** offsets on such a pool. Even that remains far above the current lower bound. The [ratio obstruction](energy.md#2-what-the-target-forces) quantifies how repeated ratios could defeat the test. The finite passes alone do not predict its limiting behavior.

## Other lines

* [Common roots](roots.md) at the original shifts. A hit requires residual counts at least $J^{3-o(1)}$ after a shared factor is removed. Each inactive position after the first difference gives another power of $J$. A fixed pair with at least three active positions has hit probability at most $J^{-2+o(1)}$. Summing over arbitrary pairs still loses too much.
* [Three-coefficient rigidity](rigidity.md). The exceptional grandparent in the two-against-three comparison now costs $O(Y^{1/1002})$ by a finite Hankel certificate. The other fourth-root term remains. Existence of an exceptional match is open.
* [Mixed spectra](mixed.md). Stabilization holds at the explicit sufficient threshold $M\ge1000(6n)^3\lceil\log_2(12n)\rceil$, $d\ge M+6n+1$. This concerns the leading coefficient for each fixed menu.

## Reproduction

Run `bash verify.sh` here with Python 3.11 or later. It regenerates nine outputs with assertions enabled, comparing them to the stored text. The large prime experiment uses exact integers and a direct convolution cross-check through 257. The [permutation tests](moments.py) are separate. Run `bash verify.sh --prior` to include the twelve earlier Python checks and the nine discrete Lean axiom checks via Elan and Lean 4.29.0. The mixed-spectrum proof is given on paper. Neither the computational checks nor the Lean file prove the asymptotic claims.
