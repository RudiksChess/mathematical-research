# The prime-row quarter in Lean

**The unified build proves both limsups equal $1/4$.** The declaration [`Quarter.quarter`](full/Complete.lean) has no hypotheses and uses only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](full/RESULTS.md).

This development formalizes the leading constant in [the prime-row manuscript](../../research-notes/fertility-frontiers/quarter/main.tex). It does not address the secondary term or the claim about how many primes attain the sharper bound.

For a prime $p$, the row $J_p$ consists of the tortoise preimage counts of all nonempty words in which each letter present appears twice and the hare preimage count is $p$. Both counts refer to the **same target**. We use [the original word semantics](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/Joint.lean) via `Joint.Realizes`. The alphabet is the natural numbers. Every finite ordered alphabet embeds in it, and both maps preserve content.

Write $M(p)=\max J_p$ and $R(p)=(\log p)^2/\log\log p$. The result is

$$
\limsup_{p\to\infty,\ p\ \mathrm{prime}} \frac{\log M(p)}{R(p)}
=\limsup_{p\to\infty,\ p\ \mathrm{prime}}\frac{\log |J_p|}{R(p)}
=\frac14.
$$

## What the core checks

* [Rows](Rows.lean) combines prime finiteness with an explicit tail in composite rows. The expanded statement `row_classification` uses both forward maps on the same word. See the [axiom report](rows.txt).
* [Finite](Quarter/Finite.lean) proves $1\in J_p$ and $M(p)\le (2p-1)^{\lfloor\log_2 p\rfloor}$ for **every** prime. In particular, finiteness and existence of the maximum follow before taking either limit.
* [Main](Quarter/Main.lean) proves `Quarter.extraction` and `Quarter.prime_upper` without any extra hypothesis. [Quarter.lean](Quarter.lean) gives the two unconditional upper limsups and the equalities under an explicit prime-in-progression hypothesis.
* [Abundance](Quarter/Abundance.lean) gives `Quarter.many_entries_six`. One prime in $(X,2X)$ for each reduced class of modulus $3\le A\le\sqrt X/(\log X)^6$, for all sufficiently large $X$, suffices for both lower bounds. This statement is an argument to a theorem in the core. Auditing a theorem's axioms alone does not remove its arguments.
* [Limits](Quarter/Limits.lean) uses the filter at infinity restricted to prime naturals and proves it is nontrivial. It handles the possible entry zero in $|J_p|\le M(p)+1$. All logarithms use `Real.log`. The finite estimates make both numerators well defined on primes, and the proof restricts to positive scale before comparing ratios.

### Leading-term proof

The upper argument compares the two decompositions of a word. The [hare decomposition](Quarter/Hare.lean) and [tortoise trace](Quarter/Tortoise.lean) feed the [interval inequality](Quarter/Interval.lean) through [Layout](Quarter/Layout.lean) and [Guard](Quarter/Guard.lean). [Localize](Quarter/Localize.lean) places all lifts inside the first spare node on the prime path. [Truncate](Quarter/Truncate.lean) constructs a stopped tree. [Accounting](Quarter/Accounting.lean) counts short and deep lifts separately. [Lifts](Quarter/Lifts.lean) bounds their lengths.

The final optimization uses an integer cutoff and the divisibility of the stopped counts themselves. Let $P$ be their product, $t=\log p$ and $b$ the number of expanded spare nodes. If $m_1$ stops are in the first tier and $m_2$ in the second, then [Tree.cutoff](Quarter/Upper.lean) gives

$$N^{2m_1+m_2}\le P N^{2bN+2N^2}.$$

Choosing $N=\lceil t^r\rceil$ for $1/3\le r<1/2$ makes the error $o(t)$ after taking logs. The [cost estimate](Quarter/Cost.lean) uses $\log P(t-\log P)\le t^2/4$ and lets $r$ approach $1/2$. No estimate for the distribution of primes enters the upper bound.

For the lower bound, the [word construction](Quarter/Words.lean) and [arithmetic encoding](Quarter/Lower.lean) produce a [finite family of realized entries](Quarter/Family.lean). With $t=\log X$, use $\lfloor t/(2\log(10t))\rfloor-6$ labels. [Labels](Quarter/Labels.lean) reserves enough room for the progression estimate. [Choices](Quarter/Choices.lean) uses the central binomial coefficient to find enough auxiliary primes and discards small ones. Equality of two encoded products forces a permutation of the prime choices, even with repetitions. Dividing by the factorial and accounting for the floor and the change from $X$ to $p$ gives an explicit lower rate tending to $1/4$. This route needs neither a secondary expansion of the primorial nor a dyadic prime number theorem.

### Adversarial checks

The [forward enumeration](adversary.py) uses the sorting maps directly and counts inputs. It covers all 425,062 inputs through length eight up to order-preserving relabeling, with multiplicities one or two. It tests 16,927 jointly positive targets and 38,193 spare intervals. The [recorded witnesses](adversary.txt) explain two delicate hypotheses.

* On $101022$, the spare $01$ has balance one and contains no tortoise lift. The loss of one in the interval lemma is necessary even in a prime row.
* On $1012$, the sole lift is the whole word. Dropping the double-occurrence condition breaks localization.

Both examples are consistent with the theorem. The finite checks complement the Lean proofs. See the audits of the [word identities](Quarter/Words.md), [upper argument](Quarter/Upper.md), and [arithmetic](Quarter/Lower.md).

### Reproduce the core

Run from this directory with elan, Git and Python 3. The toolchain and package revisions are pinned. The Mathlib cache is optional.

```sh
lake exe cache get Mathlib.NumberTheory.Chebyshev Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
bash verify.sh --replay
```

The script builds the library, checks [28 core declarations](Audit.lean) and [four classification declarations](Rows.lean) against the standard axiom list, compares the forward search to its saved output and, with `--replay`, runs Lean's replay checker on the Quarter modules. The replay uses the imported environments. It is separate from an independent external check of all transitive dependencies.

### Unified build

The separate [Lean 4.35 build](full/Complete.lean) applies [the compact Dirichlet nonvanishing theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean) to the prime-distribution problem via [Banthia's estimate](https://github.com/anotb/grh-bridge-lean/blob/ab0e8163e21bc233c03754a61094256d8d1bb962/ErdosGRH/Bridge/PsiAP.lean). The deduction from the estimate is in [PrimeSupply.lean](PrimeSupply.lean). It compares the prime-power sums in the given class at $X$ and $3X/2$, then subtracts a global bound for the higher powers. The two extra powers of $\log X$ in the modulus restriction absorb the absolute constant in the estimate.

Run `bash full/verify.sh --replay` for a fresh build. The script prints its workspace path under `.lake/`. It checks out the pinned dependencies and [prepares copies](full/prepare.py) of the two word libraries from their exact Git objects. For Lean 4.35 it makes two simplifications explicit in the copied proofs and uses the new Mathlib name for a product inequality in two files. The theorem statements stay unchanged. The full build is substantially larger than the core and requires network access on first use. Set `LEAN_NUM_THREADS` to control concurrency. The script checks the final axiom lists and [expanded theorem statement](full/Challenge.lean). The optional `--replay` step covers the [60 listed modules](full/replay.txt).
