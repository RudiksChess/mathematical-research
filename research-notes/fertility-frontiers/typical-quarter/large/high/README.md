# High Fourier frequencies and the arithmetic projection audit

**Rudik Rompich · 15 December 2026 · internal research notes**

The [typical quarter conjecture](../../README.md) remains open. This investigation concerns one family of large-prefix witnesses. It separates two questions. How many different offsets come from the hits at one prime? How often do primes receive enough hits?

## What survived the attempts to break the proof?

At a prime $p>3$ choose one intercept $x(d)$ per direction $d$ in a finite set $D\subseteq\mathbb F_p$. Let $S$ contain every nonzero value of $x(d)+id$ for $i=0,2,3,4$. The [Lean proof](Projection.lean) gives
$$
 |D|^4\le (|S|+1)^7.
$$
Thus **four slopes suffice**. For the [five-pool construction](../projections/README.md), disjoint prime pools and one label per prime and residue make the products $b<p$ distinct at a hit. The six offsets from each product have common difference $b$ before deleting zero. With $F(p)$ hitting tuples this gives $|S|\ge F(p)^{4/7}-1$.

* [Word audit](words.md). An independent partition calculation verifies the transformations on paper. Forward enumeration tested every eligible prefix through length four. The weakening that demands positivity only of the donor fails for $321445$. Its prefix $32144$ has zero tortoise count, and the transformed word loses positivity.
* [Projection audit](projection.md). Using all six slopes gives a proposed improvement to $|S|\ge F(p)^{82/143}-1$. The argument needs injectivity of a **dilated** difference. Using the ordinary difference fails on 2,737 of the 16,807 test graphs over $\mathbb F_7$. The six-slope argument has no Lean verification.

## What changed in prime placement?

Use the [thinned family](../thin.md) with $H=X^{0.161}$, label exponent $0.00372$ and cap exponent $0.03775$. Here $b\asymp X^{0.805}$ and $M=\sum_u 1/b_u\asymp X^{0.0029946}$ over the tuples $u$. A sufficient condition for placement is
$$
 X^{-1}\sum_{X<n\le 2X}|F(n)-M|^2=o(M^2/\log X).
$$
For a reduced frequency $t/q$ take the least absolute numerator. An active prime is a prime dividing $q$. The following cutoffs refer to the part of the Fourier series with negligible normalized squared norm. The estimates are proof drafts.

| Active primes | [Previous cutoff](../projections/sieve.md) | [New cutoff](spectral.md) |
|---|---:|---:|
| One to three | All | All |
| Four | $X^{0.30}$ | $X^{0.5138}$ |
| Five | $X^{0.16}$ | $X^{0.1979}$ |

Averaging squared coefficients over the numerator first takes advantage of the factored label phases. For four active primes the fifth, passive prime supplies extra averaging. The [rational neighborhood bounds](arcs.md) also remove bands around many fractions at once.

## The next test

The [signed pair estimate](pairs.md) would suffice. Keep differences $\Delta=t/q-t'/q'$ modulo one with $0<|\Delta|<1/X$, and write $k=\operatorname{lcm}(q,q')\Delta$. After the shared-prime estimates, the following three cases remain within the same set of active positions.

| Active primes | Common primes of $q,q'$ | Upper scale of $\lvert k\rvert$ |
|---|---:|---:|
| Four | Zero | $X^{0.288}$ |
| Five | One | $X^{0.449}$ |
| Five | Zero | $X^{0.61}$ |

Start with the first row. For each coprime pair $q,q'$ the integer $k$ fixes both numerators by modular inversion. Seek an upper bound $o(M^2/\log X)$ on the signed sum in equation (1) of [the pair note](pairs.md) restricted to that row. It has the shortest determinant range and retains the passive-prime average. For the second row an [exact contraction](shared.md) eliminates the sum over lifts at the common prime.

No cancellation estimate for the three rows is claimed. Even success for all three, together with the label supply, would give only a small positive exponent for this family. With the four-slope inequality the resulting reciprocal weight would be $\gg X^{0.0017112}/\log X$. The typical quarter strategy seeks exponent one.

## Reproduction

From this directory run the following commands separately as needed.

    bash verify.sh                 # five new Python checks
    bash verify.sh --lean          # also check Projection.lean and its axiom report
    bash ../verify.sh --lean       # include ten earlier Python checks

The Python scripts use the standard library. Lean uses the dependencies in [prime-quarter](../../../../../formalizations/prime-quarter). The recorded outputs cover [words](words.txt), [projections](projection.txt), [axioms](projection-lean.txt), [spectral estimates](spectral.txt), [pair counting](pairs.txt) and [shared-prime contractions](shared.txt). The scripts check finite identities, examples and arithmetic margins. The asymptotic arguments require mathematical review.

OpenAI Codex and its agents assisted with the proofs, code and writing. This is an internal review with no priority claim.
