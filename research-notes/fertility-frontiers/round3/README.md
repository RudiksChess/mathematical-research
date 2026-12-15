# Stack-sorting research · third review packet

Rudik Rompich · December 15, 2026

These research notes were developed with OpenAI Codex and three agents.
They contain proposed mathematical arguments, finite experiments and
two new Lean theorems. External review and a systematic novelty check
remain open. See [round one](../README.md) and [round two](../round2/README.md)
for earlier results and sources.

## Does any prime occur on the diagonal?

The target is a word in which **every letter occurs exactly twice**.
Let $H(w)$ and $T(w)$ count its preimages under hare and tortoise.
We ask whether both can equal the same prime $p$. The multiplicity
restriction matters. For unrestricted words, [Defant and Kravitz](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf#page=5)
established that every nonnegative integer occurs as a common fertility.

**The proposed reduction makes each fixed prime a finite problem.**
For $p$ prime, it suffices to check two types of words.

| Search variable | Required equality | Length limit |
|---|---|---|
| Double-occurrence $X$, with fresh maximum $n$ appended twice | $H(Xnn)=T(Xnn)=p$ | $3\lvert X\rvert+4\le p$ |
| Nonempty $U$ with multiplicities at most two and $H(U)>0$ | $D_H(U)=T(U)=p$ | $3\lvert U\rvert+5\le p$ |

Here $D_H$ sums products of hare counts over binary cuts including
the two endpoints. Either success gives a double-occurrence witness,
using the joint paper's completion construction in the second case.
The length limits apply to the search variables. A completed witness
can be longer.

The [seven-alphabet search](diagonal-seven.txt) and the
[middle-word search](middle-twelve.txt) found no prime equality.
**If the written reduction is correct, these computations exclude
all primes through 43 at every length.** The search spaces grow rapidly.
This does not establish the conjecture for all primes.

### Proof dependencies

1. [The linear reduction](prime.md) uses [canonical hare cuts](../round2/overlap-cut.md)
   and a simultaneous induction for crossing a prime block. Check the
   induction when the last child is prime and the previous child is a unit.
2. [The half-prime estimate](half.md) controls the cost of splitting a
   nonunit block and proves $T(w)\le |w|$ at balance one.
3. [The sharper estimate](third.md) uses $b(w)\ge3e(w)-8$ for $H(w)\ge3$
   and excludes a residual count-four case using the [gap theorem](gap.md).
   This is where the final bounds and the limit 43 come from.
4. [The thirteen row](thirteen.md) separately obtains the exact list
   $T\in\{0,1,2,4,6,7\}$ at $H=13$. Only six positions are needed for
   its two finite case checks. Forward and inverse computations agree.

### What Lean proves

For every hare-positive word $w$, **with no multiplicity cap**, and
every prefix $v$ including $w$ itself,
$$
 H(w)\ge2^{\max(0,\delta(v))},
 \qquad \delta(v)=\#\text{strict ascents}-\#\text{strict descents}.
$$
[BalanceBound.lean](BalanceBound.lean) proves this and the whole-word
case against the actual preimage counts. For an admissible prefix
obtained by removing the last letter, both endpoint cuts contribute
if the maximum is new. A repeated maximum does not increase balance.
When that shorter word is inadmissible, a positive root split descends
and its two counts multiply as a lower bound. The prefix argument
then uses the same split at the location where the prefix stops.

The [gap classification](gap.md) proposes exactly seven possible
values of $H(w)/2^{\delta(w)}$ below two, including a sharp minimum
length of $3d-1$ when $H=2^d$ and $\delta=d\ge1$. This classification,
the prime reduction and the search correctness proofs remain outside Lean.

## Other directions

- [Support ordering](support.md) proposes the full adjacent interchange
  inequality at order zero, counting targets obtainable from the same input
  under both maps. [Integer moments](moments.md) handles swaps involving
  a singleton or adjacent positions among the three largest letters.
  General swaps at order two remain open. The [table](checks.tsv)
  covers 1,252 comparisons through length ten. There are 342 support ties,
  with no reversals or ties at orders one through four.
- [Tortoise witnesses](TORTOISE_PRIMES.md) use a divisor of $4f-1$.
  The proposed mean minimum length is $O_k(X/\log X)$ both among
  integers through $X$ and primes through $X$. The sieve bounds a possible
  exceptional set. It does not give a sublinear bound at every count.
  A seed of length 41 at $f=1031$ completes to 162 positions at $k=2$.

## Reproduction

Run the following from this directory. Set `JOINT_ROOT` to the absolute
path of [joint-fertility at 978bf0b](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77)
when it is outside the usual neighboring checkout.

| Command | Coverage |
|---|---|
| `bash verify.sh` | Round-three Python checks, independent table sizes and recorded diagonal witnesses |
| `bash ../verify.sh --lean` | Python for all three rounds and the three Lean axiom reports |
| `bash replay.sh` | Full C++17 enumeration from the pinned Git objects and comparison with both stored tables |
| `python3 shifted.py 1031 -k 2 --count` | Explicit uniform tortoise example with inverse count |

The default checks use Python 3.9+ with the standard library. The full
C++ replay is separate because it visits 1,806,336,383 middle candidates.
Its first program checks every normalized doubled target ending in its
maximum pair through seven classes. Its second checks all normalized
words ending at a maximum through length twelve with multiplicities
at most two, a superset of the required middle words. The axiom
reports use only propext, Classical.choice and Quot.sound.

## Open problems

The next prime outside this replay is 47. The present bounds allow
length 14 in both searches. A useful next step is to exploit restrictions
on the small counts of the interior blocks before increasing the search.
Other priorities are a proof for all integer-moment swaps, a uniform
sublinear tortoise construction, and formalizing the prime crossing lemma.
