# The seven row has just two entries

**Proposition.** For a double-occurrence word w, if H(w) = 7 then T(w) ≤ 1. Both (7,0) and (7,1) occur. In particular (7,7) is impossible.

Here H and T count distinct preimages under the hare and tortoise stack-sorting maps. All intermediate words have multiplicities at most two. Write δ for the number of strict ascents minus the number of strict descents. Put H(∅) = T(∅) = 1. Let Nⱼ(X) be the sum over cuts into j **nonempty** consecutive factors of the product of their H counts. Thus N₁(X) = H(X) for nonempty X. Write D(X) = 2H(X)+N₂(X) for nonempty X.

The proof uses only the following facts from [Joint stack-sorting fertilities of double-occurrence words](https://github.com/RudiksChess/joint-fertility), sections 2 and 5–6.

- A hare output puts all maximal letters at the end. For a fresh maximum m above a nonempty X, H(Xm) = D(X) and H(Xmm) = 3H(X)+3N₂(X)+N₃(X). These follow by placing the nonempty factors into two or three slots, allowing empty slots. T(Xmm) is the binary cut sum for T, including empty parts.
- A word with positive H remains so upon deleting its first letter. Two nonempty H-positive pieces with a nondescending boundary concatenate to an H-positive word. Thus if H(X) = 0 every contributing binary split of X descends. Also N₂(X) ≥ 1 for any H-positive X of length at least two.
- Lemmas 7 and 8 imply T(w) > 1 ⇒ δ(w) ≥ 1, H(w) = 1 ⇒ δ(w) ≤ 0, and 2 ≤ H(w) ≤ 3 ⇒ δ(w) ≤ 1.

## A rigidity fact for two

If H(W) = 2 and δ(W) = 1, then either W is a strictly increasing pair and N₂(W) = 1, or N₂(W) ≥ 4.

Indeed, a doubled maximum would require three nonempty children by the placement coefficients. Both boundaries must descend, since merging would give a positive two-child term. The child counts multiply to at most two, so their balances sum to at most one. Two descents followed by the final ascent contradict δ(W) = 1.

Write W = Um with a single maximum. If H(U) > 0 then N₂(U) = 0, forcing U to be a singleton. Otherwise every positive binary cut A|B of U descends, giving δ(A)+δ(B) = 1. Each such cut costs at least two, hence there is one cut of weight two. In W the cut A|Bm contributes H(A)D(B) ≥ 2H(A)H(B) = 4 to N₂(W).

## An improved balance bound

For 1 ≤ H(Q) ≤ 7 one has δ(Q) ≤ 2. Equality is impossible when H(Q) = 7.

Induct on length, using the quoted small-count bounds and considering only δ(Q) ≥ 2. Whenever children have product at most seven, their balances sum to at most two by induction. Indeed there is at most one child of count four or greater, in which case every other count is one. Otherwise at most two counts exceed one, each at most three. To have sum at least two requires product at least four.

If Q = Xmm, then H(X) > 0 would force H(X) = 2 by δ(X) ≥ 1 and the placement coefficients. But N₂(X) ≥ 1 would give H(Q) ≥ 9. Thus H(X) = 0. A binary cut must descend and has weight at most two, so δ(Q), the sum of the two child balances, is at most one. If only ternary cuts contribute, both boundaries descend since otherwise merging gives a binary cut. Their balances sum to at most two, giving δ(Q) ≤ 1.

For Q = Wm with a single maximum, if H(W) = 0 all positive cuts descend. The child balances of each cut sum to δ(Q), hence exactly two. Each cut costs at least four, so only one is possible. For H(Q) = 7 this cut has factors of counts one and seven by primality. By induction their balances sum to at most one, impossible.

Otherwise 2 ≤ H(W) ≤ 3 because δ(W) ≥ 1. For H(W) = 2 the rigidity fact leaves only an increasing pair, giving δ(Q) = 2 and H(Q) = 5. For H(W) = 3 one must have N₂(W) = 1. Write W = aV with first letter a. Deletion gives H(V) = 1, so δ(V) ≤ 0 and a is strictly below the first letter of V. If V has length at least two, cutting after the first two letters of W gives another positive cut by deletion, impossible. If V is a singleton, W is an increasing pair of count two, another contradiction. This proves the bound.

## The doubled root

Assume H(w) = 7 and T(w) > 1. Then δ(w) ≥ 1. Write w = Xmm, where m is the maximum and X is nonempty of even length. Thus δ(X) ≥ 0.

If H(X) > 0, the case H(X) = 2 is excluded by N₂(X) ≥ 1 and the placement coefficients. For H(X) = 1 one gets N₂(X) = N₃(X) = 1 from the same coefficients and N₂(X) ≥ 1. Hence X has length at least three. Deleting the first letter gives a suffix of count one, with balance at most zero. The first boundary must descend, because otherwise cutting after two letters gives another positive binary cut. This contradicts δ(X) ≥ 0.

Suppose H(X) = 0 and N₂(X) > 0. Every positive binary cut descends, so its two balances sum to δ(w) ≥ 1. Each costs at least two, hence there is one such cut, of weight two, and N₃(X) = 1. Its count-two factor has balance one, and its count-one factor has balance zero. Refining the count-two factor into two pieces gives at least one positive ternary cut, and at least four unless that factor is an increasing pair, by the rigidity fact. Thus it is an increasing pair. If the count-one factor had length at least two, refining that factor would give another ternary cut. Hence it is a singleton, making |X| = 3, impossible.

Finally suppose H(X) = N₂(X) = 0. Every positive ternary cut has two descents and balances summing to δ(w)+1 ≥ 2. By the improved balance bound its weight is at least four, so there is only one cut of weight seven. Its three counts must be 7,1,1 in some order, whose balances sum to at most one. This contradiction finishes the proof.

## Witnesses

- **21321344** gives (7,1). Each 213 has both counts one and D(213) = 4. In the ternary hare split of 213213, a cut must follow the first 3 since no hare-positive factor can span the two separated maxima or end below its maximum. The other cut can be anywhere in either copy of 213. The split with an empty middle factor is counted twice, giving 4+4−1 = 7. The tortoise split at the center contributes one and δ(21321344) = 0 forces uniqueness.
- **1214433255** gives (7,0). A cut must follow 44, and 332 has both counts zero. Thus the tortoise binary split cannot contribute. The hare split must use 12144|33|2, of weight H(12144) = 3·0 + 3·2 + 1 = 7.

This is a written argument for review. No machine-checked proof or priority claim is made.
