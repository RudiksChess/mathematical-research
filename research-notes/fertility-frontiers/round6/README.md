# How many prime factors can two sorting maps detect?

Rudik Rompich · December 2026 · research notes for independent review

**Update.** [Round seven](../round7/README.md) subsequently verified
the classification on actual words in Lean with a coarser finite
bound. The formalization notes below describe round six.

Fix a positive integer $n$. On a target word with each letter present
exactly $k$ times, count the inputs that produce that word in one
hare pass and in one tortoise pass. Call the two counts $H$ and $T$.
Keep $H=n$ fixed and let $T$ vary. Denote the resulting set by $J_k(n)$.

**Proposed theorem.** For every $k\ge2$, write $\Omega(n)$ for the
number of prime factors counted with multiplicity.

| Condition | Possible tortoise counts |
| --- | --- |
| $\Omega(n)<k$ | Finitely many, all at most $2^{(\log_2(2n))^2/4}$ |
| $\Omega(n)\ge k$ | Every sufficiently large integer |

This holds even if only the largest letter is required to occur
exactly $k$ times and the other multiplicities are arbitrary.
The former prime versus composite criterion is the case $k=2$.

For example, fix **eight hare preimages**. With two copies of each
letter every $T\ge6$ occurs. With three copies every $T\ge42$ occurs.
With four or more copies $T\le16$. These are sufficient bounds.
Thus the same pair $(8,42)$ is possible for $k=2,3$ and impossible
for every $k\ge4$. The number of prime factors of eight is three,
even though only one distinct prime occurs.

## Proof and implications

1. [Finite side](finite.md) proves an inequality for minimum cuts of
   arbitrary words and identifies the prime factors at equality.
   A change in the required number of pieces between maps consumes
   prime factors of the leading hare coefficient. The equality case
   retains the tortoise count exactly.
2. [Cofinite side](cofinite.md) constructs uniform words when a
   factorization into $k$ nontrivial factors exists. Two words share
   internal labels, and changing the lengths of their constant pieces
   fills every residue class. The proof treats even $k$ with all
   factors three separately.
3. [Arithmetic consequences](arithmetic.md) recover $\Omega(n)$
   from membership at one prescribed $T$ across multiplicities.
   They give a sharp family for the cut inequality, consequences
   for generating functions and the cases $n=0,1$.
4. [Audit](audit.md) reviews the previous crossing induction and
   gives a second proof of the reduction used in the prime paper.

The maps come from [Defant and Kravitz, Stack-sorting for words](https://arxiv.org/abs/1809.09158).
The question here concerns two counts on the same target. Separate
attainability of the counts does not suffice. Earlier work in this
repository supplies the $k=2$ case and the overlap and balance tools.
These notes were developed with OpenAI Codex. No independent review,
claim of priority, submission or complete formalization is implied.

## Replay

Run from this directory using unoptimized Python 3.9+.

~~~bash
set -euo pipefail
python3 -B check.py | diff -u results.tsv -
python3 -B audit.py | diff -u audit.tsv -
python3 -B boundary.py
python3 -B witness.py 2 2 2 --t 42
~~~

* [check.py](check.py) compares direct forward stacks with recursive
  inverse counts for 52,609 nonempty normalized words of lengths
  one through seven. For the 7,752 equality cases it independently
  searches for the disjoint factors. It also checks all 454 generated
  targets listed in aggregate in [results.tsv](results.tsv), including
  $k=2$ through $9$. Each row of the second table tests one consecutive
  cycle of $k(k+1)$ values from the threshold and one extra value
  211 above the threshold. The last column gives the longest word.
  The generator is separate from the interval counter.
* [audit.py](audit.py) tests both crossing assertions against
  forward histograms through length eight under the cap of two.
* [boundary.py](boundary.py) checks the sharp equality family, zero
  and constant examples for $2\le k\le50$, plus the unit example with
  zero tortoise preimages through $k=12$.
* [witness.py](witness.py) takes **factors** as positional arguments.
  Their number specifies $k$. Omitting the target prints a witness
  at the construction's threshold. A smaller target may be attainable
  even if this routine cannot produce one.
* [CutBound.lean](CutBound.lean) uses only Lean 4.29.0 and Std.
  Run with that toolchain via `lean CutBound.lean` or use the parent
  verification script with its Lean option. The two theorems check
  the arithmetic induction for abstract cut traces and the saturated
  root implication. In the interpretation, the list contains prime
  factors of the leading hare coefficient, and the relation pairs
  each prime with the corresponding tortoise count in (7). Lean
  does not verify the translation of words to traces, the analytic
  bound, or uniform completion.

## Highest-value remaining checks

Review the whole-word-to-trace argument, particularly (5) and the
separated-maximum product, and check the two completion chains in
the cofinite proof independently. A stronger result would determine
the least tail threshold, or exactly which products in (7) can
coexist under uniform multiplicities. The current proof establishes
neither. It also leaves the previous prime diagonal question open.
