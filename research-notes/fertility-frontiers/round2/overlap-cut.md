# Canonical cuts and quantitative balance

For either stack-sorting map S, call a word admissible when it has a nonempty inverse image. Write F for its preimage count. All multiplicities are allowed.

## A closure property

If XY and YZ are admissible and Y is nonempty, then XYZ is admissible.

**Proof.** Induct on the length of Z, the empty case being immediate. Let m be the maximum of YZ. Since XY ends in its maximum, all letters of XY are at most m. If Y ends in m, then in the hare case Z consists only of copies of m. These may be appended by supplying additional empty slots at the maximum. In the tortoise case Z consists of admissible gaps each followed by another m, since all gaps after the first m are individual tortoise outputs. Append those same gaps to XY in the root output rule.

Otherwise all letters of XY lie strictly below m. The root rule for YZ begins with a concatenation of admissible slots before the first m. For hare there are r+1 such slots with r the multiplicity of m, for tortoise there are two. Choose a positive decomposition and locate the slot containing the last letter of Y. Write it as Y'Z' with Y' a nonempty suffix of Y. Since this slot ends before the first m, Z' is a strictly shorter prefix of Z. Apply induction to XY and Y'Z', overlapping in Y'. Replace every preceding slot by the empty word and this slot by XYZ'. All labels in the modified slot are below m and it is admissible. Keep the remaining slots and maxima unchanged. This is a valid decomposition of XYZ.

## Unique decomposition

In a nonempty word w the maximal contiguous admissible intervals partition the positions. Singletons cover w, and overlapping intervals merge by the closure property. Hence every admissible interval lies in a unique maximal block. Every decomposition into nonempty admissible factors refines this partition, which is the unique one with a minimum number of factors. In particular no adjacent canonical blocks have admissible concatenation.

Let Nⱼ(w) count decompositions into j nonempty factors, weighted by the product of their F values. Set G(w,z) = Σⱼ Nⱼ(w) zʲ, with G(∅,z) = 1. If B₁,…,Bᵣ are the maximal blocks, then

    G(w,z) = ∏ G(Bᵢ,z),
    Nᵣ(w) = ∏ F(Bᵢ).

Indeed all cuts are independent refinements inside the blocks. In particular a recursion for a fresh hare maximum m appended k times can be written

    H(wmᵏ) = Σⱼ binom(k+1,j) [zʲ] G(w,z).

For a fresh tortoise maximum followed by the identical terminal run the analogous coefficient is binom(2,j).

## Quantitative hare balance

Write δ for strict ascents minus strict descents. For every word with H(w) > 0,

    H(w) ≥ 2^δ(w).

In fact, for nonconstant w = Xmᵏ with X below m, if X has r maximal hare blocks, then

    H(w) ≥ binom(k+1,r) 2^(δ(w)+r−2).

To prove this, adjacent blocks must descend. Indeed two positive words having nondescending boundary concatenate admissibly by grafting the first word at the leftmost postorder leaf of the second. If the maximum of the first word equals that leaf's label, extend its terminal maximum run by the leaf's multiplicity and use empty slots. This argument works for any multiplicities. Thus δ(w) = Σ δ(Bᵢ) − (r−1) + 1. The coefficient for the canonical partition and induction on the shorter blocks give the strengthened estimate, with constants as the base case. Since binom(k+1,r) 2^(r−2) ≥ 1 when 1 ≤ r ≤ k+1, the general estimate follows.

For k = 2 and |X| ≥ 2, one has H(w) ≥ 2^(δ(w)+1). The cases r ≥ 2 follow immediately. For r = 1, it suffices that N₂(X) ≥ H(X)/2. To see this, a constant X has N₂(X) = |X|−1. Otherwise write X = Ymᵃ with Y nonempty below its maximum m (local to X). Let Cⱼ(Y) = Σᵢ binom(j+1,i)Nᵢ(Y). Binary cuts of X split before or at Y's end, or within the maximal run. Including the two outer endpoints gives

    2H(X) + N₂(X) = C_{a+1}(Y) + Σ_{j=1}^a Cⱼ(Y).

Here the cuts before or at Y's end put a first factor in front of a (a+1)-slot split of the remaining part of Y, including the possibility of an empty remainder. The coefficient of Nᵢ(Y) on the right is binom(a+3,i+1) minus 1 when i=1, by binomial summation. For i=1 its ratio to the coefficient in Cₐ(Y) is (a+4)/2 ≥ 5/2. For 2 ≤ i ≤ a+1 the ratio is

    (a+3)(a+2) / [(i+1)(a+2−i)] ≥ 4(a+2)/(a+3) ≥ 3.

Hence N₂(X) ≥ H(X)/2 follows. For r = 1 this yields H(w) ≥ (9/2)H(X) ≥ 2^(δ(w)+1).

All arguments are written proofs for review. No formal verification or literature priority claim is made.
