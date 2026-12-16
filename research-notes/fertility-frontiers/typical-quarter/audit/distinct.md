# Repeated branching with coprime siblings

**Rudik Rompich · proof draft**

The [square construction](balanced.md) can be modified so no pair of large siblings in the balanced subtree has equal count. The whole balanced part survives [removal of identical codes](twins.md). We can also impose it in the proposed lower bound of [the three-generation argument](three.md).

## 1. Two coprime roots at each level

Start with the two [seed words](../branching.md#1-what-the-census-cannot-see) of counts $1099,1133$. These are relatively prime, and their respective binary sums $4124,4069$ are units modulo those counts. Each seed has just one large vertex.

Maintain two words of counts $h,g$ and binary sums $d,f$, with $(h,g)=(h,d)=(g,f)=1$. Join them by a fresh full binary maximum after moving them to disjoint descending alphabets. Put
$$
 b=hg,\qquad D=gd+hf,\qquad N=2bE-D(D+b)
$$
for the product series. Then $(b,D)=1$ by reduction at each factor, as checked in [Lean](Balanced.lean). In particular $N\ne0$ and the [length and coefficient estimates](../../round9/transfer.md) give $|N|\ll b^4$, because the joined length is $O(h+g)$. Choose two ordinary shifts successively with
$$
 q_1=D+bs_1,\quad(q_1,2N)=1,\qquad
 q_2=D+bs_2,\quad(q_2,2Nq_1)=1.
$$
As in [the square construction](balanced.md#1-a-square-that-restores-coprimality), $2\le s_i\le(\log b)^{O(1)}$ suffices. In the second sieve there are still only $O(\log b)$ primes since $q_1\ll b^2$. The ordinary lift identity $2bD_i'=q_i^2+3bq_i+N$ gives two units with coprime counts. The children in each word are the original two roots, each on a separate alphabet. The binary tree on large vertices has doubled its leaf count. Every split in it has children with different counts.

The same growth proof works with $l_j=\max(\log h_j,\log g_j)$ and $R_j$ the larger degree. Explicitly, the minimum log count doubles at least, the maximum log count is at most $4l_j+O(1)$ at the next step, and $R_{j+1}\le 2R_j+(\log b)^{O(1)}+1$. Hence $R_j\le \exp(O(j+1))$ and $l_{j+1}\le2l_j+O(j+1)$ from the bound $D/b\le 2R_j$. Both log counts are comparable with $2^j$. The [direct word tests](distinct.py) cover both roots through depth three. The [coefficient computation](distinct.txt) reaches depth thirteen and 8,192 large leaves per tree. This computation checks the inductive formula on particular examples. It does not verify all depths.

## 2. Keeping many distinct prime offsets

Use Section 3 of [the first construction](balanced.md#3-passing-to-prime-counts) with the root of larger count at each level. For $Q=2^{0.00001L}$ choose one prime marker $q\in(Q,2Q]$ missing from counts carrying at least half the mass in [the three-generation construction](three.md). Use the reciprocal-mass averaging in [Section 4 of the square construction](balanced.md#4-keeping-the-lower-exponent-with-a-deep-subtree). Attach the marker by full binary joins. It cannot be erased at the new root. Any other nearest spare has count dividing the original record count, which is coprime to $q$. Inside the marker every branch has coprime siblings. In the final lift the marker remains the root of the same attached subtree.

The original high-order family can also use distinct large siblings throughout. The [alphabet](../../round18/analytic.md) adds only side factors of counts at most 150 to a single path. In the [private-prime product](../../round17/private.md#3-typical-draws-have-enough-private-primes) every retained factor has a prime divisor missing from every other retained factor. Thus its count differs from every other retained count, even if they have some common divisors. Subsequent ordinary lifts above that product add no new branching. This extra property is unnecessary for preserving the marker itself.

At the final placement use count and degree budget $A=2.79302$, reciprocal mass exponent $s=0.29798$, and $y=2^{5.885L}$. These follow by multiplying each original count by $q$, adding the marker degree $O(Q)$, and cancelling its fixed series when testing equality of normalized order-two records. The strict inequalities are
$$
 2A+s=5.88402<5.885,\qquad 0.05063\cdot5.885=0.29795755<s .
$$
The [determinant comparison](inputs.md#3-prime-distribution-and-collisions) therefore retains the proposed exponent $0.05063$. Each retained offset admits a witness with a balanced subtree of $\gg\log p$ large leaves surviving the repeated-sibling deletion, and hence $\gg_r\log p$ retained branch vertices after deleting any fixed $r$ terminal layers.

This supplies witnesses with the specified geometry. It leaves open how many offsets require that geometry in every witness. Moreover, the prefixes here still have count below the square root of the prime, so [the prefix restriction](capacity.md) applies.
