# Stack-sorting research · second review packet

Rudik Rompich · December 15, 2026

Working proofs developed with OpenAI Codex and its agents. The results below
are candidates for mathematical review. Priority, external validation and
publication remain open. The [first packet](../README.md) contains the
definitions, sources and dependencies. In particular $H(w)$ and $T(w)$
count the preimages of a target under hare and tortoise separately, while
$C(w)$ counts inputs producing that target under **both** algorithms.

## 1. How the order of repeated letters changes agreement

Start with the [finite rearrangement inequality](order.md). Given the same
list of multiplicities, assigning the **smallest multiplicities to the
largest letters** maximizes the probability of agreement. Reversing this
assignment minimizes it. Each improving adjacent swap of unequal sizes
strictly increases the total and weakly increases every final free-gap count.
For example, the three permutations of the multiset 112 all agree, while
only two of the three permutations of 122 agree.

The [arbitrary-profile theorem](profile.md) explains how far apart the
extremes can be. For $N$ positions with largest class $K=o(N)$, scan
classes from largest letter to smallest, starting with $f=1$. If a class of
size $r$ exceeds $f$, add $(r/N)\log(N/r)$ to a running sum $H_*$.
After every class update $f\gets f+\min(f,r)$. For fixed $q\ge0$ the
proposed rate is
$$
 \left(\frac{\sum_{C(w)>0}C(w)^q}{\#\text{ input words}}\right)^{1/N}
 =L_q e^{-H_*}+o(1).
$$
Here $L_q$ is the [ordinary permutation rate](../theorem.md).
At $q=1$, $L_1=1$. The error is additive. One family of profiles has
limiting rate $L_q$ in one order and zero in reverse order.
For [uniform multiplicities](threshold.md) the critical scale is
$\log k\asymp n/\log n$. For fixed $k$, the [correction term](correction.md)
gives a relative correction of order $(\log n)/n$ and the leading
total variation distance to the Poisson limit.

The [audit](audit.md) gives a quantitative entropy estimate, checks the
hypotheses behind the earlier comparison and explains the independent
reconstruction tests. The profile argument needs a bound on the number
of templates **per output**. A global count alone can lose an exponential
factor. This is the main point to check in the transition to mixed profiles.

## 2. Prime diagonal obstructions

The proposed complete rows for double-occurrence targets are

| Hare count | Possible tortoise counts | Targets in the same order |
|---:|---|---|
| [5](../five.md) | 0, 1, 2 | 4412321355, 221133, 4234211355 |
| [7](seven.md) | 0, 1 | 1214433255, 21321344 |
| [11](eleven.md) | 0, 1, 2 | 121325544366, 211325443566, 523114532466 |

The [canonical factorization](overlap-cut.md) proves that overlapping
admissible intervals merge, for either map and arbitrary multiplicities.
This forces a unique coarsest positive cut and gives $H\ge2^\delta$ on
hare-positive targets. The eleven proof uses this factorization and the
crossing argument for five. The six-letter word 231145 itself has
$H=T=11$. It contains singleton letters, explaining why the
double-occurrence assumption matters.

The six-letter **alphabet** test in [eleven-results.txt](eleven-results.txt)
covers all 113,400 possible targets ending in the forced maximum pair.
Among them, 243 have hare count eleven. Their tortoise histogram is
62, 166 and 15 at zero, one and two. This checks one alphabet size.
The proposed upper bound at every size depends on the proof.

## 3. Short words with prescribed hare fertility

The [square-root construction](../SHORT_HARE.md) supplies the series rules.
The [cubic construction](CUBE.md) tunes a residue and a quadratic remainder.
[Two control words](FOURTH.md) yield length $O_k(f^{1/4})$ for every
fixed $k\ge2$. [Three control words](SIXTH.md) give $O_k(f^{1/6})$ for
fixed $k\ge3$ by also using a tripled maximum. These bounds apply to all
positive counts $f$, with constants depending on $k$. They concern
length. The prime search and the optional inverse count can be expensive.

For example, a seed of length 55 completes to a [579-position word](witness-1007976.txt)
with each of 193 letters occurring three times and exactly 1,007,976
hare preimages. The suite recomputes this by a binary inverse recursion.
The large-parameter tests evaluate coefficients without building the words.
Check the modular steps and the last two rounding inequalities in the
sixth-root argument particularly carefully.

## Reproduce and extend

From the parent folder run `bash verify.sh` with Python 3.9+ or
`bash verify.sh --lean` with the [pinned Lean dependency](../README.md#reproduction).
For the first two rounds only [the earlier descent lemma](../Descent.lean) is formally verified. [Round three](../round3/README.md) adds balance and prefix proofs.
From this folder run `bash verify.sh` for just the second round.

| Test | Scope |
|---|---|
| check_seven.py, check_eleven.py | Forward histograms through length eight at multiplicities at most two, selected larger profiles and explicit witnesses |
| check_overlap_cut.py | Both maps on all 52,609 nonempty normalized words through length seven |
| check_skeleton.py | Decoding the two postorders in both directions, including empty and all-tied inputs |
| check_templates.py, profile.py | Entire common-count tables at every split on selected profiles, then all 127 profiles through size seven for template bounds |
| order.py | 5,700 two-step comparisons |
| critical.py, correction.py | Exact insertion checks and numerical asymptotic illustrations, with tolerance for floating-point variation |
| cube.py, fourth.py, sixth.py | Arithmetic identities, independent seed counts and uniform completions |

To generate targets from this folder use `python3 fourth.py 10000019 --count`
or `python3 sixth.py 1007976 -k 3`. The built-in sixth-root test increases
the recursion limit temporarily for the large completed example.

## Next questions

1. Can one classify high-balance blocks at a general prime $p$? The next
   unaddressed diagonal here is $(13,13)$. A proof must allow a shorter
   block with equal prime counts on a mixed profile.
2. Can the third-order correction be obtained using only double letters?
   Logarithmic witness length and a general sublinear tortoise construction
   remain open in these notes.
3. Does the finite ordering theorem extend to the common-count moments
   at $q=0$ or $q=2$? The insertion proof currently covers $q=1$.
4. Can the profile estimates be sharpened to multiplicative equivalents
   across the transition? The fixed-$k$ expansion alone gives no uniform
   error as $k$ grows.
