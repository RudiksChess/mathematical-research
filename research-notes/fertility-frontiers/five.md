# Excluding the five diagonal

**Proposition.** For any word with multiplicities at most two ending in its doubled maximum, if H = 5 then T ≤ 2. In particular no double-occurrence word realizes (5,5), because the hare output rule puts every copy of the maximum at the end, and all copies are retained. This covers every position of the second maximum, including adjacent copies and empty tails.

H and T count distinct preimages under hare and tortoise, respectively. Use the joint manuscript's ordered-cut rules and balance δ (strict ascents minus strict descents, equalities ignored). All words have multiplicities at most two.

## Two observations

1. If T(W) > 0 then every nonempty prefix R satisfies δ(R) ≤ δ(W). Indeed induct on a positive decomposition W = UVm, m maximal, V strictly below m. If both children are nonempty, δ(W) = δ(U) + δ(V) + e + 1, where e ≥ −1 is the boundary sign. This dominates δ(U) by nonnegativity of δ(V), and dominates δ(U) + e + δ(R') for every nonempty prefix R' of V by induction. An empty child reduces to appending a maximum. In particular, if X ends above the first letter of L and every nonempty prefix L' of L has δ(L') ≤ 0, then T(XL') = 0, since δ(XL') < δ(X).

2. Call a nonempty word L tight if H(L) = 1 and δ(L) = 0. All its nonempty prefixes have balance at most zero. To see this, a nonconstant tight word must fill every child slot at its maximum (two slots at a single maximum or three at a double maximum), since an empty slot gives at least two placements. Each child has H = 1, hence balance ≤ 0 by Lemma 8 of the joint manuscript. Every boundary is a descent, since a nondescending boundary permits merging the two children by the admissible concatenation lemma and yields extra placements. Three children would give negative total balance, so there are two tight children. Induction now proves the prefix claim. Also T(L) ≤ 1 by Lemma 7.

## Shape of small hare counts

For H = 4 or 5 one has δ ≤ 2. With H = 5 and δ = 2, call the word high. We claim every high word Q is either a strictly increasing triple, or has the form

    Q = Q₀ L m   or   Q = L Q₀ m,

where Q₀ is high, L tight, m a fresh maximum, the child boundary descends and H of the concatenation of the two children vanishes. Consequently every prefix of Q has balance ≤ 2.

Prove these assertions simultaneously by induction, using the manuscript bounds H = 1 ⇒ δ ≤ 0 and 2 ≤ H ≤ 3 ⇒ δ ≤ 1. We need consider only δ ≥ 2.

For a doubled maximum with one nonempty child, its three placements force child count one and δ ≤ 1. With two nonempty children the three placements force both counts one. A nondescending boundary yields a merged word and three further placements, impossible. The descending boundary then forces δ ≤ 0. With three nonempty children, any nondescending boundary would yield a two-child term, already excluded. Their balances sum to at most two by induction and the product budget ≤ 5 (at most two non-unit factors, and if two then both two). Two descents and one final ascent yield δ ≤ 1.

For a single maximum write Q = Wm. If H(W) > 0, the endpoint cuts contribute twice H(W), forcing H(W) = 2 by δ(W) ≥ 1. Only one interior cut of weight one is possible, and there must be one since W has length at least two and deletion of its first letter preserves admissibility. Write W = aV with a its initial letter. Then H(V) = 1 and δ(V) ≤ 0, so a is strictly below the first letter of V. If V has length ≥ 2, cutting after the first two letters of W gives a second positive cut by the same deletion lemma and admissibility of the increasing pair. Thus Q is a strictly increasing triple and H(Q) = 5.

If H(W) = 0, every positive cut of W is interior and descends. Thus δ(Q) equals the sum of the child balances. By induction and the product budget, the sum is at most two. To reach two each positive cut costs at least four, so there is a unique one. When H(Q) = 5, primality forces a high and a tight child. The claimed prefix bound follows directly by induction.

## An obstruction to crossing a tight block

Suppose F is tight, Q high, and H(FQ) = 0. Then

- T(FQ) ≤ 2.
- T(PFQ) = 0 whenever P is nonempty and ends above the initial letter of F.

In both statements assume the resulting word still has multiplicities at most two. The boundary F|Q descends by the admissible concatenation lemma. Prove both statements simultaneously by induction on Q. Write W for F or PF.

If Q = abc with a < b < c, the maximum of F is ≥ c, since otherwise the cut F|ab gives positive H(Fabc). Positive T(Wabc) requires every letter ≤ c, so F ends in c. The separated-maximum identity gives T(Wabc) = T(W) T(ab) = 2T(W). This suffices by observations 1 and 2.

If Q = Q₀ L m, then H(FQ₀) = 0. Indeed, if F contains a letter ≥ m, FQ₀ ends below its maximum. Otherwise a positive H(FQ₀) permits the cut FQ₀|L before m in FQ. In every positive tortoise split of WQ before the last maximum, the cut must occur exactly before L. An earlier cut would leave a right factor ending in L after a descent, forbidden by observation 1, and a later cut would leave a left factor ending in a nonempty prefix of L after that descent. Therefore T(WQ) ≤ T(WQ₀)T(L), and induction applies.

Finally suppose Q = L Q₀ m. Both boundaries W|L and L|Q₀ descend, and H(LQ₀) = 0. In a tortoise split of WLQ₀ before m, any cut strictly before the end of W leaves a nonempty suffix of W followed by LQ₀, impossible by the second induction claim. A cut inside L or just after L violates observation 1 on the left. For a cut inside Q₀ or at its end, write R for its nonempty prefix on the left. Then δ(WLR) = δ(W) − 2 + δ(R) ≤ δ(W). If W = PF, this is strictly below δ(P), so the left factor cannot be tortoise-positive. If W = F, a positive left factor would force δ(R) = 2. This is impossible for the following reason.

**Prefix detail.** A prefix R of a high Q₀ with δ(R) = 2 is either Q₀ itself or obtained by stripping one or more final wrappers Q' L' m' down to their high left children. Indeed, the high shape above shows that L' Q' m' has no proper prefix of balance two, and Q' L' m' can have such a prefix only inside Q'. Moreover H(LR) = 0 by repeated use of the same left-child argument used for H(FQ₀) above. Thus induction applied to F L R gives T(FLR) = 0.

The sole remaining cut is W|LQ₀, of weight T(W)T(LQ₀), at most two for W = F and zero for W = PF. This proves the obstruction.

## The final split

Suppose H(Xnn) = 5 and T(Xnn) > 1, with X below n. Then δ(Xnn) ≥ 1 by Lemma 7. A two-child term would force both counts one by its three placements. A nondescending boundary would allow merging and three more placements. A descending boundary cancels the final ascent, giving total balance at most zero, contrary to δ(Xnn) ≥ 1. A one-child term is also impossible: H(X) = 1 would yield three placements of X plus three more placements splitting off its first letter when |X| ≥ 2, while |X| = 1 gives only three. Hence every contributing ternary split has three nonempty children with descending boundaries and adjacent pairs of zero hare count. Their balances must sum to at least two. By the same product budget every such split has weight ≥ 4. The unique split therefore has weight five, one high and two tight children, and δ(Xnn) = 1.

The high child cannot be first by observation 1. If X = F Q L with F,L tight and Q high, a positive tortoise cut of X is forced just before L, as in the obstruction proof, giving T(Xnn) ≤ 2. If X = F L Q, cuts strictly before the end of F are excluded by the obstruction, cuts in or after L but before Q by observation 1, and cuts in Q or at its end by the prefix detail and obstruction. Alternatively the entire cut analysis of the case Q = L Q₀ m above applies verbatim with W = F, Q₀ = Q, m = n. Only F|LQ remains and has weight ≤ 2. This proves the proposition.

## Sharpness on double-occurrence words

The entire H = 5 row is therefore exactly (5,0), (5,1), (5,2). Here are witnesses, with digits denoting letters.

- 221133 gives (5,1). After removing 33 the only positive binary cut is 22|11. For the hare ternary cuts there are three placements of 22|11 and two further cuts 2|2|11 and 22|1|1, all of weight one.
- 4234211355 gives (5,2). Use Lemma 5 (the outer product rule) with A empty, B = 23, C = 2113, v = 4, n = 5. The counts of C are both one by the forced cut 2|11. The counts of B are both two and D_H(B) = 2+1+2 = 5.
- 4412321355 gives (5,0). All positive cuts must break after 44, since nothing lower can follow the last 4 in a valid factor. The remaining word 123213 has both ordinary counts zero by the separated maximum formula and T(21) = 0. Thus the hare ternary split must use 44 as a single factor and divide the remainder in two. Its contribution is D_H(12)D_H(21) = 5 by the gap identity.

This argument is a written deduction from the two draft lemmas and basic admissibility facts. It has not been formalized in Lean or independently refereed.
