# Which residues force a split?

**Rudik Rompich · finite computation conditional on the packing characterization**

For each prime $p$ and nonzero offset $a$, consider **all** witnesses $V=Yv$ from the [offset definition](../transfer.md). Take the rooted tree on spare vertices, including the fresh last maximum, with no change to small doubled vertices. At every vertex discard all groups of siblings whose hare counts repeat, including their subtrees. Do this before visiting the remaining children. The rule deliberately discards even nonidentical siblings of equal count. A child with unique count could never have been deleted as one of a group of identical codes. This test and [pattern deletion](patterns.md) use different information.

Write $r(V)$ for the second largest remaining child count at the root, zero if there are fewer than two children. Let $f(V)$ be the maximum such score over all retained vertices. Our three statistics for each $(p,a)$ are the **separate** minima of $H(Y),f(V),r(V)$. They may be attained by different words. The test
$$
 b_{\min}>p^\beta,\quad f_{\min}>B
$$
means every witness needs a large prefix and has a retained branch with two distinct child counts above $B$. Replacing $f$ by $r$ forces the split at the root. For a prime root, all child counts are pairwise coprime by the [product congruence](../audit/capacity.md#2-from-codes-to-primes).

## How the minima are computed

Use [packing.cpp](../packing.cpp) with the compile flag `-DFORK_CENSUS`. Iterate the same regions and closed spare atoms as the [packing algorithm](../structure.md). For a fixed list of spare children, the remaining children depend only on the constant coefficients of their series. The score is the maximum of the root score and the retained child scores. This is increasing in each child score. For equal truncated series and equal defect, terminal flag and donor flag, keep the smallest score. This loses no necessary information, since classification by count and all later choices depend only on the stored data, and the [order budget](../inventory.md#4-truncation-pruning-and-checks) suffices for all subsequent coefficients. Disjoint copies can realize child minima simultaneously under the packing rule. Constant tight leaves have no spare vertices.

Each closed atom goes to a strictly later derivative bucket than those of its children. Its score is finalized before use. The bucket key is the linear coefficient, whereas the equality test on siblings uses the **constant** coefficient. Closing either spare mode creates just one spare vertex. The list of nearest spare children is unchanged by rearrangement of the intervening full joins. At a final eligible hit, minimize the three scores separately over hits. Storage uses 16 bits since the run stops at 65,536 and the prefix count is at most $p/2$.

[The summarizer](forks.py) checks $0\le r_{\min}\le f_{\min}$ and, for $f_{\min}>0$, $f_{\min}(f_{\min}+1)\le b_{\min}$. Indeed a fork with two different positive counts of size at least $f_{\min}$ forces their product into a lower bound on prefix count by the full and spare product inequalities, even when it lies below the root. Removing the new columns reproduces the SHA-256 digest of the [previous prefix census](../audit/prefix.txt) on all 10,122,108 pairs. This does not independently verify the two new minima. The output is conditional on the full structural characterization and its implementation.

## Results

In $(32768,65536]$ there were 7,206,153 pairs. Each entry below counts **pairs**, with $B=64$ meaning both child counts strictly exceed 64. The [complete output](forks.txt) also gives the sums weighted by $1/p$ and the first joint hits.

| $\beta$ | Prefix alone | Also a split above 8 | Also a split above 32 | Also a split above 64 | Also a root split above 64 |
|---|---:|---:|---:|---:|---:|
| $3/5$ | 5,598,989 | 1,833,721 | 182,412 | 1,027 | 1,027 |
| $3/4$ | 901,929 | 227,036 | 35,400 | 1,027 | 1,027 |
| $4/5$ | 80,442 | 10,108 | 418 | 78 | 78 |

At $(p,a)=(65203,34416)$ the minima are $(8811,89,89)$. Join the words $2314566$ and $22331455$ on descending disjoint alphabets and append a fresh maximum to form the full binary join $Y$. They have respective counts 89 and 99. Direct recursion gives
$$
 H(Y)=8811,\quad D(Y)=65203,\quad E(Y)=295228,\quad T(Y)=612.
$$
A fresh final lift gives the witness. The [direct check](markers.txt) also verifies the smaller pair $(101,42)$, whose prefix count is 18.

At the theorem's threshold $B=1024$ the [geometric bound](../branching.md#1-what-the-census-cannot-see) precludes even a single such split at these sizes. The [larger explicit prime](prime.txt) demonstrates existence far above this threshold. We have no minimality certificate for that prime. Neither finite calculation implies an asymptotic frequency.
