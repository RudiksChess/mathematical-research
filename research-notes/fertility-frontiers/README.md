# Fertility frontiers • review packet, December 15, 2026

Working notes for Rudik Rompich. These are proposed proofs developed with
OpenAI Codex and its agents. No priority, independent review, journal submission
or arXiv posting is claimed. Lean checks the descent lemma in Descent.lean and the general balance
and prefix bounds in [BalanceBound.lean](round3/BalanceBound.lean). The numerical checks are supporting evidence.

We consider one pass, with the hare rule splitting at the first maximum and
the tortoise rule at the last. Each letter is retained. $H(w),T(w)$ count
distinct input words giving target $w$ under each rule. A $k$-uniform word
uses every letter present exactly $k$ times. Unless indicated, $N$ is the
word length, $n$ the number of distinct letters and $K$ the largest multiplicity.

## The typical quarter conjecture

The [typical quarter investigation](typical-quarter/README.md) asks whether the two
prime-row ratios converge to $1/4$ in relative density. The [large-modulus review](typical-quarter/large/README.md)
proposes a typical coefficient of $0.01298$. The [prefix restriction](typical-quarter/large/upper.md)
and [branching bound](typical-quarter/large/patterns.md) isolate the remaining witnesses. The [offset census](typical-quarter/experiments.md)
compares two algorithms through 4,096 and extends one through 131,072.
Sixteen Lean lemmas check parts of these arguments. The [high-frequency investigation](typical-quarter/large/high/README.md) adds a [Lean proof of the projection bound](typical-quarter/large/high/Projection.lean) and isolates three classes of close frequencies. The conjecture remains
open. The Lean result below covers the extremal limsups.

## The sharp quarter on prime rows

The [Zenodo preprint](https://doi.org/10.5281/zenodo.25266600) ([PDF](quarter/main.pdf)) and [review notes](quarter/README.md)
give the simultaneous $1/4$ limsup and a matching second term.
The proof uses a direct upper bound on the original word and the
recent machine-checked Dirichlet zero theorem for the lower bound.
It supersedes the open status recorded in the earlier packets.
The [finite prime example](quarter/witness.py) needs no zero theorem.

## Eighteenth review packet

[Round eighteen](round18/README.md) audits the [earlier proofs](round18/audit.md)
and proposes $c=1.36\cdot10^{-6}$ for [typical rows](round18/rows.md).
The [weighted sieve](round18/quarter.md) reaches the quarter in the binary
subset on a family with at most two prime factors. It could miss all primes.
The [centered product test](round18/energy.md) for the prime quarter passes
on every tested prime in $(1024,16384]$ for the larger construction.
Its asymptotic hypothesis remains open. The new proof bypasses this test.
See also [common roots](round18/roots.md), [rigidity](round18/rigidity.md),
[mixed spectra](round18/mixed.md) and [reproduction](round18/verify.sh).

## Seventeenth review packet

[Round seventeen](round17/README.md) proposes a fixed coefficient on the scale
$(\log X)^2/\log\log X$ for both the number and the size of large values
on almost every row. The [explicit inventory exponent](round17/rootfinish.md)
is $10^{-13}$, using [prime powers](round17/private.md) and
[projection of the moments](round17/rootadic.md). The
[analytic proof](round17/power.md) gives another route to a positive power.
The [planar transfer](round17/prime-colors.md) and
[centered second moment](round17/exceptions.md) give a smaller exceptional set.
The [common-root test](round17/grid.md) on the original family and the prime-row
quarter remain open. See the [review guide](round17/review.md) and
[verification](round17/verify.sh). Statements of open problems in the earlier
packets describe the position at those rounds.

## Sixteenth review packet

[Round sixteen](round16/README.md) proposes a [typical-row bound](round16/logarithm.md)
with denominator $\log(2+\log^*X)$ using a [two-sided moment estimate](round16/balance.md).
The [cost of the present schedule](round16/barrier.md) matches this loss.
See [record growth](round16/growth.md), [third moments](round16/skew.md),
[prime offset tests](round16/energy.md), [mixed densities](round16/profile.md)
and [verification](round16/verify.sh). The fixed-power inventory and
unconditional quarter remain open.

## Fifteenth review packet

[Round fifteen](round15/README.md) proposes [a typical-row denominator](round15/subpower.md)
smaller than every positive power of $\log^* X$. The key step
[counts collisions by the last dense suffix](round15/dense.md).
See also [record growth](round15/growth.md), [continuation recovery](round15/rigidity.md),
[prime frequency](round15/quarter.md), and [mixed spectra](round15/profile.md).
The fixed-power estimate and the unconditional quarter remain open.
The [verification suite](round15/verify.sh) includes five Lean lemmas.

## Fourteenth review packet

[Round fourteen](round14/README.md) proposes an [exact growth exponent](round14/pressure.md)
for restricted histories with or without coprimality, a [converse for typical prime rows](round14/growth.md)
and an [eventual polynomial description](round14/profile.md) for a family of
letter-dependent rules. The [collision test](round14/orders.md) and the
unconditional quarter remain open. See the [verification suite](round14/verify.sh).

## Thirteenth review packet

[Round thirteen](round13/README.md) gives an ordering restriction and
quantitative bounds for two steps against three or more. The collision
exponent clears the target on [specified ranges](round13/ranges.md).
A [depth hierarchy](round13/growth.md) explains the limits of fixed-depth
constructions on typical primes. The global bound and the unconditional
quarter remain open. See the [verification suite](round13/verify.sh).

## Twelfth review packet

[Round twelve](round12/README.md) gives local forms of three-coefficient
rigidity and proposes a sharp typical scale for the original construction.
The recursive construction reaches a larger scale with a remaining
factor of $2^{\log^* X}$. Global rigidity and the unconditional quarter
remain open. See the [proof guide](round12/lean.md) and [checks](round12/verify.sh).

## Eleventh review packet

[Round eleven](round11/README.md) gives a proposed superlinear lower
bound on coprime construction paths. It reduces the typical-row problem
to a smaller collision count, supplies a sharp shallow asymptotic and
checks the finite collision inequalities in Lean. The [census](round11/jets.txt)
extends through 524,288. Both main asymptotic targets remain open.

## Tenth review packet

[Round ten](round10/README.md) connects the frequency of near-extremal
prime rows to a local residue count, constructs many distinct cut
polynomials, and verifies the finite transfer construction in Lean.
The projection to two coefficients remains open. See the
[proof guide](round10/lean.md) and [reproducible checks](round10/verify.sh).

## Ninth review packet

[Round nine](round9/README.md) proposes an equivalence between the two
sharp prime-row conjectures, a stronger lower bound for typical rows and
a second-order estimate using products of the first primes. The
unconditional quarter is open. See the [finite checks](round9/verify.sh).

## Eighth review packet

[Round eight](round8/README.md) studies growth within the finite prime rows.
It proposes upper and lower constants, a quantitative estimate for typical
rows, structural constraints on extremizers and an exact extremal law for
binary cut sums. These are written arguments with [finite tests](round8/verify.sh).

## Seventh review packet

[Round seven](round7/README.md) verifies the full finite versus cofinite
classification in Lean on the two sorting functions, including both
zero axes. The independent [clean build](round7/verify-lean.sh) checks
the dependencies and all new modules from source. Its quantitative
bound is coarser than the written estimate in round six. The new
initial segment and mixed tie rules are written results with tests.

## Sixth review packet

[Round six](round6/README.md) proposes a classification for every
multiplicity $k\ge2$. A positive hare row is cofinite precisely when
the count has at least $k$ prime factors with multiplicity. The proof
also gives an alternative to the prime crossing argument. Lean verifies
the arithmetic induction on abstract cut data. The proof connecting
these data to words and the uniform construction are written arguments.

## Fifth review packet

[Round five](round5/README.md) adds a Lean proof for the whole progression
$283+130j$ and all seven known realizations in the row $H=17$. It
proposes a finite versus cofinite classification of rows, lower bounds
for finite row sizes, large Cartesian products of attainable counts,
a one-divisor criterion and new estimates for short witnesses.

## Fourth review packet

[Round four](round4/README.md) gives Lean certificates for prime
diagonal values 223, 233 and 283. This settles existence. Earlier
notes about the search for a first example describe the state before
these certificates. A proposed density theorem, a finite search for
the least such prime, subpolynomial hare witnesses and strict moment
inequalities are separate written results awaiting review.

## Third review packet

[Round three](round3/README.md) gives a proposed finite reduction for
every prime, a sharper size bound and a replay through 43. It also
extends the agreement analysis and gives shorter tortoise witnesses
for almost all prime counts.

## Second review packet

[Round two](round2/README.md) extends this work to the seven and eleven
rows, shorter hare witnesses and the dependence of agreement on the order
of the multiplicities. The verification command below runs all seven rounds.

## 1. What to review first

[Five preimages](five.md) proposes the exact $H=5$ row of the double-occurrence
joint spectrum. Its key step blocks tortoise cuts crossing a tight prefix.
A counterexample would need to invalidate the small-count classification,
the crossing argument, or a base lemma. Please read the proof before consulting
the numerical results. The hypotheses on the terminal maximum matter.

| Target | H | T |
| --- | ---: | ---: |
| 4412321355 | 5 | 0 |
| 221133 | 5 | 1 |
| 4234211355 | 5 | 2 |

The argument would eliminate the diagonal pair $(5,5)$ for all lengths.
The [seven argument](round2/seven.md) treats $(7,7)$ separately. The [forward check](crosscheck.txt)
covers every normalized input of length at most nine with multiplicities at most
two and maximum repeated twice. A [second check](five-results.txt) includes
every double-occurrence input on five letters.

[Descent.lean](Descent.lean) independently trims the prime search in the
separated case of Theorem 10 of the joint draft. For a prime $p$,
if $D_H(UmVm)=T(UmVm)=p$ with $U,V$ below $m$, $V$ nonempty and
multiplicities at most two, then the strictly shorter $V$ has the same two
counts. Here $D_H$ is the weighted binary cut count. This reduction does not
eliminate the cases of a single maximum or adjacent maxima. The proof specializes
the pinned prime-middle lemma to an empty outer tail.

## 2. How short can a witness be?

[Hare construction](SHORT_HARE.md) • [Generator](short_hare.py) •
[Tortoise obstruction](TORTOISE.md)

The new seed uses a quadratic term plus a controlled remainder. Combined with
multiplicity completion this gives a proposed $O_k(\sqrt f)$ upper bound for
hare at **every** positive fertility. For example, the seed for 10,007 has 147
positions. The tortoise proof explains why simply copying that adjustment
cannot work. A logarithmic upper bound for all $f$ remains open in these notes.

For either rule and $d=k$ (hare) or $d=1$ (tortoise), the earlier forced-cut
lemma gives $L(ab)\le L(a)+L(b)+kd$ for $a,b\ge 2$. Use two increasingly
relabeled witnesses on disjoint alphabets, putting the larger alphabet first.
Follow with $d-1$ descending constant blocks of length $k$ below both alphabets
and append a fresh largest letter $k$ times. All $d$ cuts are forced. Thus
a logarithmic bound for primes suffices for all integers by prime factorization.
The Catalan shape bound supplies the matching lower bound $L(f)\ge\log_4 f$.

## 3. What is typical?

- [Moment definitions and separator proof](theorem.md) gives existence of the
  permutation moment rates, with a direct transfer argument for $K=N^{o(1)}$.
- [Typical log fertility](typical.md) gives a convergent series for conditional
  entropy per position and a law of large numbers, with its own sparse regime.
- [Compressed tree comparison](transfer.md) strengthens **both** single-map
  results to $K=o(N)$. In particular at any fixed $k$ the ratio of the two
  degrees of noninvertibility has $n$th root tending to one. Which degree is
  larger, and whether their ratio diverges, are separate questions.
- [Overlap](overlap.md) treats common inputs and mixed moments under
  $K\log^2(N+1)=o(N)$ and gives a counterexample to extending that conclusion
  to all $K=o(N)$.
- [Agreement](agreement.md) gives an exact insertion recurrence and a proposed
  sharp asymptotic for fixed $k$. For two copies each, the probability of
  identical outputs on the same input is asymptotic to $e/\binom{2n}{2}$.
  [Computed values](agreement.tsv) compare exact probabilities to the expression.
  This is different from equality of two inverse-image counts.

## Reproduction

From this folder, run `bash verify.sh` with unoptimized Python 3.9+ and a C++17 compiler (Clang or GCC).
Use `bash verify.sh --lean` to include the Lean proofs. That step expects
a neighboring checkout of [joint-fertility at 978bf0b](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77)
or set JOINT_ROOT to the absolute path of that checkout. It uses the pinned Lean
toolchain and Lake dependencies. The axiom audit printed propext, Classical.choice
and Quot.sound. No private services or external data are needed for the Python tests.

| File | Check |
|---|---|
| check_five.py | Forward histograms and three exact witnesses |
| crosscheck.py | Separate enumeration, marked-rank coupling, entropy identities |
| moments.py | Simulated and inverse counts, collision and common statistics |
| agreement.py | Full marked-gap histograms for small cases, recurrence through 100 classes |
| common_check.py | Common-fiber recurrence for all 52,610 normalized words through length seven |
| short_hare.py | Arithmetic parameters, inverse seed and uniform counts |
| check_tortoise.py | First two post-leading coefficients on bounded-length words |
| round6/boundary.py | Sharp cut family and small-row witnesses |
| round6/audit.py | Both crossing assertions through length eight |
| round6/check.py | Leading coefficients, equality factors and uniform constructions |
| round7/initial.py | Extremal rows and all terminal-run targets through length twelve |
| round7/forward.py | Mixed tie rules against independent forward histograms |
| round7/mixed.py | Ordered sign assignments, constructions and a reversal family |

## Sources and remaining review

The [uniform manuscript](https://github.com/RudiksChess/stack-sorting-fertility/tree/3f9ad41ff591049e64f164c81aa51710a9962557)
supplies the completion construction. The [joint draft](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/paper/main.tex)
supplies the small-count balance and cut lemmas. See
[Defant and Kravitz](https://arxiv.org/abs/1809.09158) for the maps and
[Defant and Propp, Theorem 2.5](https://arxiv.org/pdf/2002.07144#page=7)
for the known permutation degree limit. The two manuscripts credit
[He](https://doi.org/10.5281/zenodo.24665846) for the separate double-occurrence
spectra. Targeted searches for the map names with agreement, noninvertibility,
entropy and joint fertility did not establish priority. No external reviewer has
validated the proof drafts. Review the crossing lemma, bounds on compressed
tree encodings, and summable majorant in the agreement proof in particular.
