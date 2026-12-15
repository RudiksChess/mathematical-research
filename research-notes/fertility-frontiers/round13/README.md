# Short continuations, collision counts and depth in joint fertility

Round thirteen of Rudik Rompich's research notes, developed with Codex and three agents. These are proposed proofs for review. The [Lean file](lean.md) covers a finite part of the recovery argument.

## What is settled by these arguments?

Use the [restricted paths](../round10/testable.md) with cut series $G=H+Du+Eu^2+\cdots$. The normalized triple is $(H,D\bmod H,N)$ with $N=2HE-D(D+H)$. Remove the longest common prefix of two histories before comparing their remaining lengths. A common prefix of count $r$ can be empty, in which case $r=1$. Let $Y$ be the cutoff on the final count.

**The two-against-three question remains open.** We can now bound how often a collision could happen and which side has to have the larger count just before the final step. In particular, the following statements do not require coprimality.

| Comparison | Proposed conclusion |
|---|---|
| Two steps against three or more | At a match on $(H,N)$, the two-step side's penultimate count $b$ and the other count $c$ satisfy $c<b<\sqrt{12}\,c$. |
| Two against three, fixed prefix | At most $(Y/r)^{1/2}Y^{o(1)}$ matching pairs on $(H,N)$. |
| Two against any longer continuation, fixed prefix | At most $(Y/r)^{9/14}Y^{o(1)}$ such pairs, summed over all longer lengths. |
| Three against at least three, fixed prefix | At most $(Y/r)^{25/21}Y^{o(1)}$ such pairs. |
| All prefixes together | At most $Y^{9/7+o(1)}$ equal-triple pairs when the shorter remainder has at most three steps. This also covers four steps against at most $\log(Y/r)/40$ and the extra ranges in [ranges.md](ranges.md). |

For a direct check without a shared initial prefix, [the enumeration](shallow.txt) compares 119,596 depth-two histories with 551,806 deeper histories through count 8,192. It found no match even on $(H,N)$. This test specifically includes nonunits and is separate from the [larger unit-triple census](../round11/jets.txt).

## Why the exponent matters

[Round eleven](../round11/README.md) gives $Y^{287/250-o(1)}$ coprime paths in a specific subfamily. If $U$ is their number and $B$ counts their unordered matching triple pairs, there are at least $U^2/(U+2B)$ distinct triples. The target is $B\ll Y^\gamma$ for some fixed
$$
 \gamma<2(287/250)-1=162/125=1.296 .
$$
The exponent $9/7=1.285714\ldots$ clears this threshold **only for the pairs covered above**. The [projection](../round11/projection.md) and [growth criterion](../round10/residues.md) need the bound on the entire chosen subfamily. For example, long continuations with many small shifts on both sides can fall outside every estimate here.

### Proof guide

1. [Ordering](ordering.md) compares variances via arithmetic-geometric mean and a rational interval certificate. [Small ratios](small.md) handles the remaining 25 initial configurations. [The sign proof](sign.md) sharpens the skew bound and eliminates a possible zero in the divisor test.
2. [Collision counting](shallow.md) proves summability of $(H/r)^{-9/7}$ over the descendants of any prefix. Extrapolating the lifted invariant to a formal count of zero gives a nonzero integer divisible by the unknown penultimate count. The argument for three steps also controls isolated exceptional roots.
3. [Longer continuations](ranges.md) separates the costs at the last three ancestors. [Section 3](ranges.md#3-remaining-target) states the remaining counting problem.
4. [Recovering integer parts](ledger.md) addresses an alternative route through products. At fixed exact mean the ambiguity in higher cumulants is bounded independently of a large shift. A divisor argument recovers the mean up to a subpower cost under additional hypotheses on the interior coefficients. These hypotheses have yet to be established for general products.

## A separate result on typical primes

The [depth hierarchy](growth.md) concerns a different depth, the number of spare vertices on a branch of the canonical hare tree of a reduced witness. It applies beyond the restricted histories. Let $t=\log X$, $l=\log t$, $R(X)=t^2/l$. The proposed typical log heights and log cardinalities at bounded spare depth are

| Maximum spare depth | Order for typical primes in $(X,2X]$ |
|---|---|
| One | $t$ |
| Two | $t^2/(l^2\log l)$ |
| Three | $t^2/(l\log l\log\log l)$ |
| Any fixed $d\ge2$ | $R(X)/(\log^{(d-2)}l\,\log^{(d-1)}l)$ |

Here $\log^{(0)}l=l$. The proof gives upper bounds for arbitrary reduced witnesses at these depths and matching constructions. For the [round twelve lower threshold](../round12/typical.md) of order $R(X)/2^{\log^*X}$, the minimum required spare depth is asymptotic to $\log^* X$ on a density-one set of primes. This explains why fixing the number of spare levels cannot remove the remaining loss. It leaves open what unrestricted depth can achieve. The prime-row limsup bracket using the [Chen–Gupta–Li preprint](https://arxiv.org/pdf/2507.08296v2#page=3) remains $[221/900,1/4]$.

## Reproduction

Run `bash verify.sh` here with Python 3.9+ to compare six outputs. Run `bash verify.sh --lean` with the [pinned toolchain](lean.md) for the clean Lean build and eleven axiom checks. The [recorded output](lean.txt) covers finite moment and divisor identities. The interval certificates, pair counts and analytic arguments are outside that formalization.

## Next proof targets

* Use $c<b$ and the nonzero divisor in [Section 2](shallow.md#2-a-divisor-forced-by-the-final-lift) to test the remaining ordering against $D\bmod H$. This residue is still unused in the two-against-three bound.
* In [the remaining region](ranges.md#3-remaining-target), control the number of different grandparents compatible with a fixed opposing parent. A subpower count for one grandparent at a time still permits too many grandparents.
* Quantify the number of possible interior sums in [the product recovery test](ledger.md#4-recovering-the-integer-part-from-a-divisor), or find a different way to retain the integer part of the mean across repeated products.
