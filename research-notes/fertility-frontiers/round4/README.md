# Prime diagonals, short witnesses and agreement moments

Research notes for Rudik Rompich, December 15, 2026. Developed with
OpenAI Codex and three agents. These are local review drafts. Novelty
and external mathematical review remain outstanding.

## Start with the three examples

For a target word $w$, let $H(w)$ and $T(w)$ count its preimages
under hare and tortoise. A double-occurrence word has each of its letters
exactly twice. The question in the [joint manuscript](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/paper/main.tex)
is which primes occur as $H(w)=T(w)$ for such a word. The manuscript
already covers all composite diagonal values.

| Prime | Positions | Distinct letters | Inputs common to both preimage sets | Lean |
|---:|---:|---:|---:|---|
| 223 | 28 | 14 | 0 | [Certificate](Prime223.lean) |
| 233 | 26 | 13 | 10 | [Certificate](Prime233.lean) |
| 283 | 42 | 21 | 0 | [Certificate](Prime283.lean) |

For example this word gives 223 preimages under each map.

    13 11 10 7 6 3 3 2 1 2 5 1 4 5 6 7 8 9 8 4 9 10 11 12 13 12 14 14

All three [target words](targets.py) have kernel-checked proofs of
double occurrence, primality by trial division and the two counts using
the definitions of the pinned joint manuscript. Each proof concludes
with a theorem of type Joint.Realizes p p and an existential theorem.
The displayed intersections come from [enumerating both inverse sets
and simulating all inputs](check_targets.py), recorded in [the table](targets.tsv).
Only the individual existence results are formally certified here.
The 283 example is convenient for the progression. A different
construction in the same note uses only 38 positions.

## What the written proofs would establish

1. [The explicit progression](progression.md) realizes $283+130j$ for
   every integer $j\ge0$, giving infinitely many prime examples.
2. [The unified construction](unified.md) gives a witness of length
   $o(N)$ on a set of relative density one among primes and separately
   on a density-one set of integers. [A second construction](density-one.md)
   covers odd values using another pair of residue classes. It builds on
   [the two-parameter family](density.md). The [other seeds](seeds.md)
   document intermediate results.
3. [The quantitative sieve](quantitative.md) combines both families to
   bound the number of missed primes through $X$ by
   $O(X(\log\log X)^2/(\log X)^2)$. This is asymptotic. The
   [finite divisor test](coverage.tsv) succeeds for 17,481 of the 78,498
   primes through one million. A failing test leaves the prime undecided.
4. [The finite search](search.md) uses a [balance lemma](balance-three.md)
   and a cut bound to reduce primes through 283 to words through length 35.
   Its exclusions depend on the proof of the three-block reduction and
   the finite enumeration. If correct, 223 is the smallest prime value.
   This says nothing about which witness is shortest.
5. [The coprime-modulus construction](CRT_HARE.md) proposes that for
   every fixed $k\ge2$ and $\varepsilon>0$, any positive hare fertility
   $f$ is attained by a $k$-uniform word of length
   $O_{k,\varepsilon}(f^\varepsilon)$. This is about hare alone.
   Separate approaches give a [multiplicity-dependent bound](GENERAL_HARE.md)
   and [explicit growth with varying multiplicity](VARIABLE_HARE.md).
6. [Moment ordering](integer-order.md) concerns the **intersection**
   count $C(w)$, with moments $\sum_w C(w)^q$. For each positive integer
   $q$, moving the smaller of two unequal adjacent multiplicities to
   the higher letter strictly increases the moment. The [support
   criterion](support-equality.md) classifies ties at order zero.
   [Finite checks](expanded.tsv) cover 2,845 adjacent comparisons
   through total size 11 for orders one through six, with 684 support ties.

## Reproduction and review

Run the following from this directory with Python 3.9+ and Clang or GCC.

    python3 check_targets.py
    python3 unified.py 646 5 41 --enumerate
    bash verify.sh
    (cd .. && bash verify.sh --lean)

The last command runs all four packets and requires the pinned Lean
checkout described in the [parent README](../README.md). The Python
generator [build_lean.py](build_lean.py) selects a decomposition for
each target. The replay compares its output byte for byte with the Lean
files. Lean itself checks every recurrence and numerical equality.
The axiom audit reports only propext, Classical.choice and Quot.sound.

The first priority for independent review is the prime construction
and both congruence cases of the sieve. The minimum-prime search is
logically independent of the density proof. A separate review should
check the simultaneous equidistribution step in the short hare proof.
The questions of eventual coverage of every prime, logarithmic hare
length and arbitrary positive real moment order remain open here.
