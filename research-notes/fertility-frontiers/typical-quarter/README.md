# The typical quarter conjecture

**Rudik Rompich · 15 December 2026 · working notes for independent review**

Let $H(W)$ and $T(W)$ count distinct inputs mapping to $W$ under hare and tortoise respectively. The alphabet may vary. Let $\mathcal J_p$ list distinct $T(W)$ for targets with $H(W)=p$ in which each letter present occurs exactly twice. Set $M(p)=\max\mathcal J_p$ and $R(p)=(\log p)^2/\log\log p$.

**Goal.** Show or refute that for every $\varepsilon>0$ the proportion of primes through $X$ satisfying both
$$
 \left|\frac{\log|\mathcal J_p|}{R(p)}-\frac14\right|<\varepsilon,\qquad
 \left|\frac{\log M(p)}{R(p)}-\frac14\right|<\varepsilon
$$
tends to one. **Open in this project.** The [Lean theorem](../../../formalizations/prime-quarter/full/Complete.lean) establishes the two limsups. Its eventual upper bound leaves the lower tail to control.

## What would decide the question?

For each small prime $a$ take all nonempty prefixes $Y$ positive under both rules with multiplicities at most two. Let $D(Y)$ be the sum of products of hare counts over cuts into two ordered pieces, allowing empties. Define $E(Y)$ similarly with three pieces. Keep $D(Y)=a$, and collect distinct nonzero $E(Y)\bmod a$ in $S_a$. Equivalently these are the binary offsets after appending a fresh maximum. Put
$$
 U(y)=\sum_{a\le y,\ a\ {\rm prime}}\frac{|S_a|}a.
$$

The [transfer proof](transfer.md) together with the [inverse argument](../round10/abundance.md) reduces the question to **whether $U(y)=y^{1-o(1)}$ at all large scales**. A lower bound of order $y/\log^{100}y$ would suffice. A fixed power saving on any unbounded sequence would refute the conjecture. A positive answer does not require every prime to have every residue.

| Draft result | Main dependence |
|---|---|
| [Power saving in the number of failures](transfer.md) for every coefficient below one quarter of the lower growth exponent of $U$ | Earlier word construction, second moment and uniform estimate on primes in progressions |
| [Dichotomy and frequency on the best intervals](frequency.md) | Earlier inverse theorem and the same progression bound |
| [Typical lower coefficient $3.7\cdot10^{-6}$](shifts.md), previously [$1.36\cdot10^{-6}$](../round18/rows.md) | Counting recoverable shifts, earlier arithmetic entropy estimates, simultaneous inversion and prime transfer |
| [Finite upper and lower sets and a packing criterion](inventory.md) | Cut identities, interval lemma and a two-state record of which letters can be used again |

The numerical coefficient is the most dependent on earlier unreviewed arguments. The transfer and the finite study can be reviewed separately without the entropy argument. The auxiliary prime randomizes shared residue constraints while keeping coincidences rare.

## Finite results and next test

The program obtains the same sets from above and below on all 97 primes through 512, with 2,180 prime-residue pairs. Here are partial sums rounded to eight places.

| $y$ | $U(y)$ |
|---:|---:|
| 32 | 1.77312034 |
| 64 | 2.56636940 |
| 128 | 3.98532160 |
| 256 | 6.34558638 |
| 512 | 10.38070144 |

[Per-prime bounds](inventory.txt) · [Actual residues](offsets.csv) · [Arithmetic checks](checks.txt). Run **bash verify.sh** in this directory with Python 3. The tests include a direct comparison on normalized words through length eight and a negative control showing that order one cannot always recover the shift.

These scales do not distinguish $y^{1-o(1)}$ from $y^{1-\delta}$ with a small fixed $\delta>0$. The immediate combinatorial target is to count the two-state upper records **after identifying equal residues**. Try to prove $U(y)\ll y^{1-\delta}$ along a sequence, or construct enough distinct residues to force exponent one. [The packing rule](inventory.md#5-an-exact-packing-rule-for-a-restricted-family) identifies a family where the constraint on repeated letters can be imposed exactly. Extending it to atoms of positive defect would make a general counting approach more tractable.

OpenAI Codex assisted with the arguments, computation and writing. These notes have no independent review or Lean verification. No priority claim is made.
