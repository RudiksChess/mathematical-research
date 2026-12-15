# Joint stack-sorting fertilities and the arithmetic of the first count

Research notes for Rudik Rompich, December 15, 2026. Developed with
OpenAI Codex and three agents. These are local drafts for review.
The Lean results below have been checked against the pinned definitions.
The remaining proofs have had internal checks only. Publication priority
and external mathematical review are outstanding.

## What does this add?

[Defant and Kravitz](https://arxiv.org/abs/1809.09158) introduced
hare and tortoise. They showed that unrestricted words can have any
common fertility and asked for the individual spectra on words with
two copies of every letter. See [journal Question 5.4](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf#page=15)
and [preprint Question 6.4](https://arxiv.org/pdf/1809.09158#page=21).
The [joint manuscript](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/paper/main.tex)
credits [Zixuan He](https://doi.org/10.5281/zenodo.24665846) for the
individual double-occurrence spectra and already gives composite
rows and density one in squares.

Here $H(w)$ and $T(w)$ count distinct inputs giving the same target
word $w$ under the respective maps. The target uses each letter twice.
After fixing $H(w)=n$, write $\mathcal J_n$ for the set of possible
$T(w)$. Which arithmetic properties of $n$ control this set?

## Formally checked results

* [The Lean progression](Progression.lean) proves simultaneously
  $H=143+20k+10f$ and $T=153+26k$ for arbitrary integers $k\ge0,f\ge2$.
  Taking $k=5+5j$ and $f=4+3j$ gives $H=T=283+130j$ for every $j\ge0$.
  Since $\gcd(283,130)=1$, [Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf)
  implies infinitely many prime diagonal values. The number-theoretic
  implication is outside the [Lean proof](scope.md).
* [Seven Lean certificates](Row17.lean) prove that
  $\{0,1,2,4,6,8,9\}\subseteq\mathcal J_{17}$. A direct enumeration
  and the written reduction below give the proposed reverse inclusion.
  The [earlier certificates](../round4/README.md) cover 223, 233 and 283.

## Suggested paper and review order

1. [Prime rows versus composite rows](finite.md). For $n\ge2$, the
   proposed dichotomy says that $\mathcal J_n$ is finite exactly when
   $n$ is prime. Otherwise it contains every sufficiently large integer.
   First audit the three-block reduction for arbitrary second count.
   The most important question is whether every recursive crossing
   really preserves that count. The proof also proposes a sharp upper
   bound for tortoise counts at specified length and balance.
2. [Growth of prime rows](heights.md). For every fixed $C>0$, almost
   every prime $p$ would admit at least $p^C$ different tortoise counts.
   The proof constructs different values using unique factorization
   and the prime number theorem in fixed progressions. It does not
   rely on the finiteness argument. The [series consequence](series-obstruction.md)
   instead uses the dichotomy to rule out a D-finite indicator series.
3. [A large Cartesian product](rectangle.md). Delete the same small
   exceptional set of integers from both axes. The proposed theorem
   realizes **all** ordered pairs of the remaining integers on separate
   words, including all diagonal pairs. The deleted fraction decays
   faster than any fixed inverse power of the logarithm. The
   [additional estimate](pairs.md) improves the error term. Audit the
   independence of the two divisor choices, then the uniform sieve.
4. [An explicit sufficient condition](one-divisor.md). A computer-assisted
   construction only needs a divisor of $4N-1$ between $10^7$ and
   $\sqrt N$ when $N$ is coprime to $15437822400$. The
   [finite congruence check](one-divisor.txt) ends at zero survivors.
   It leaves open whether every sufficiently large prime occurs.

These results can coexist because the set of retained coordinates
depends on the size of the square. An infinite Cartesian square on a
single set containing a prime would contradict the finite-row theorem.

## Separate witness-length questions

* [Hare](RATE_HARE.md). An explicit mean-value estimate leads to the
  proposed fixed-multiplicity upper bound
  $\exp(O_k((\log f)^{3/4}))$. The logarithmic target remains open.
* [Tortoise](finite-cover.md). A finite modular cover gives a proposed
  uniform length bound $N/100+O(\log(2N))$ for double-occurrence words.

## Reproduction

From this directory run the following with ordinary Python 3.9+.
Keep the other rounds in their original relative locations.

    bash verify.sh
    (cd .. && bash verify.sh --lean)

The second command also requires a C++17 compiler and the pinned
joint-fertility environment described in the [parent README](../README.md).
The Lean run prints each theorem's axiom dependencies. All new proofs
report only propext, Classical.choice and Quot.sound.

| Replay | Evidence |
|---|---|
| [rectangle.py](rectangle.py) | [Nine pairings of two triples of prime counts](rectangle.tsv), all inverse inputs replayed, plus further examples |
| [pairs.py](pairs.py) | [2,104 distinct offsets and four completed words](pairs.txt) |
| [heights.py](heights.py) | [Independent choices in each of three prime rows](heights.tsv) |
| [check_finite.py](check_finite.py) | [Full forward histograms through length eight and paired length ten](finite.tsv) |
| [row17.py](row17.py) | Regenerates the Lean certificates byte for byte |
| [finite_cover.py](finite_cover.py) | [43,880 congruences and 30 direct tests](finite-cover.txt) |
| [one_divisor.py](one_divisor.py) | [282,539 classes over 1,668 moduli](one-divisor.txt) plus [90 recipe checks](one_divisor_check.py) |
| [rate_hare.py](rate_hare.py) | [Exact derivative and bilinear tests and five arithmetic examples](rate-hare.txt) |
