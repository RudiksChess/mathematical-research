# A linear search bound for every prime diagonal

**Claim for review.** Fix any prime p. A double-occurrence target with H = T = p exists if and only if at least one of the following two finite tests succeeds.

1. A nonempty double-occurrence prefix X of length at most p−5 gives H(Xnn) = T(Xnn) = p for a fresh maximum n.
2. A nonempty word U with multiplicities at most two, length at most p−5, and H(U) > 0 satisfies D_H(U) = T(U) = p. Here D_H counts all binary cuts including the two endpoint cuts.

Only rank-normalized words need be tested. The second test implies existence by the middle-block completion of [Theorem 10 of the joint manuscript](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/paper/main.tex). The first test already supplies a witness. This is a finite reduction for each prime, not a uniform exclusion of all primes.

## Facts and notation

All words here have multiplicities at most two, including any displayed concatenations. H,T count hare and tortoise preimages. An H-positive word is called admissible. Use the canonical hare partition from the [overlap-cut note](../round2/overlap-cut.md). If two overlapping intervals are admissible, their union is admissible. Every positive decomposition refines the maximal admissible blocks, whose boundaries descend. Write b(X) for the sum of H products over interior binary cuts. A unit is a nonempty word of H count one. A prime block has H count p.

Use the prefix bounds δ(R) ≤ log₂ H(V) for nonempty prefixes R of an admissible V, and δ(R) ≤ δ(V) for T-positive V, where δ counts ascents minus descents. For units alone the first bound follows directly by induction. A nonconstant unit fills every maximum slot with unit children, all boundaries descend (a merge would yield another term), and appending the terminal maximum run recovers just one ascent. Each nonempty prefix therefore has balance ≤ 0. Consequently T(F) ≤ 1 for any unit F by the tortoise balance lemma, and

    T(PF') = 0

for every nonempty prefix F' of F when the nonempty P ends above the first letter of F. Indeed δ(PF') < δ(P). This also forces a binary tortoise cut of PF to occur precisely before F. An earlier cut leaves a forbidden suffix and a later cut leaves a forbidden prefix. Write D_T for the sum over all binary tortoise cuts.

## Length bound for the interior cut sum

Except for an increasing pair, every nonempty admissible W satisfies

    b(W) ≥ |W|−1+δ(W).

The increasing pair has deficit one. Constant words satisfy equality. Otherwise write W = Xm^a, a = 1 or 2, X nonempty below m. If Nᵢ counts weighted decompositions of X into i nonempty admissible pieces, the canonical-cut formulas give

    b(Xm)  = N₁ + 2N₂ + N₃,
    b(Xmm) = 3N₁ + 4N₂ + 3N₃ + N₄.

Write B₁,…,Bᵣ for the canonical blocks of X. Then 1 ≤ r ≤ a+1, Nᵣ is the product of the block counts, and Nᵣ₊₁ ≥ Σ b(Bᵢ) by refining just one block. Set e(V) = |V|−1+δ(V). Since consecutive blocks descend and the final ascent adds one,

    e(W) = a+1 + Σ e(Bᵢ).

Induct on length. Let s count blocks that are increasing pairs, so Nᵣ ≥ 2^s and Σ b(Bᵢ) ≥ Σ e(Bᵢ) − s. For a = 2 the coefficient of Nᵣ is at least three, and 3·2^s ≥ 3+s. For a = 1 and r = 2 the coefficient is two, and 2·2^s ≥ 2+s. For a = r = 1 and |X| ≥ 2 use H(X)+b(X) ≥ 2+s, since b(X) ≥ 1 by initial-letter deletion, and H(X) ≥ 2 if s = 1. This leaves only the increasing pair itself.

For H(W) = 2 and δ(W) ≥ 1, unless W is an increasing pair we get the stronger inequality b(W) ≥ e(W)+1. Indeed a single maximum with a single positive block requires 2H(X)+b(X) = 2, forcing X a singleton. Thus the only possibilities are two blocks under one maximum or three under a doubled maximum. In either case the block product is two, at most one block is an increasing pair, and the coefficient on Nᵣ is at least a+1. Hence the surplus over e(W) is at least a+1−1 ≥ 1.

## Crossing through a prime block

For a unit F and a prime block Q with H(FQ) = 0, prove these assertions simultaneously by strong induction on |Q|.

- **Prefix exclusion.** If a nonempty P ends above the first letter of F, then T(PFR) = 0 for every nonempty prefix R of Q, including Q itself.
- **Reduction.** If T(FQ) = p, there is an admissible nonempty U with D_H(U) = T(U) = p.

Write Q = Xm^a with m maximal, X nonempty below m, a = 1 or 2. Let B₁,…,Bᵣ be the canonical hare blocks of X.

**Spare slot, r ≤ a.** If max F < m, the slots F, B₁,…,Bᵣ with empty slots as needed would give H(FQ) > 0. Thus max F ≥ m. For max F > m every prefix in question and FQ itself end below a larger letter. For equality F ends in m and a = 1 by the multiplicity cap. Every proper nonempty prefix of Q ends below m. For W = F or PF, positive T(WQ) would imply that W has no larger letter and ends in its only m. The separated maximum rule now gives T(WQ) = T(W)T(X). Thus W = PF is impossible and T(FQ) = p entails T(X) = p. Since r = 1, H(X) > 0, and D_H(X) = H(Q) = p. Take U = X.

**Full slots, r = a+1.** The product of the block counts is p. Exactly one child is a shorter prime block S, the rest units. Adjoining F gives the list F,B₁,…,Bᵣ. Every consecutive pair has inadmissible concatenation and a descending boundary. For F,B₁ this follows because F B₁ and Q would otherwise merge by their overlap B₁. Let W = F or PF. No nonempty prefix of X gives T-positive output when appended to PF. Indeed if it ends in a unit child, apply the unit prefix fact at that boundary. If it reaches into S, the preceding block is a unit G, with a nonempty prefix before G ending above its first letter, so apply prefix exclusion for S.

It remains to examine T(WXm^j) for 1 ≤ j ≤ a. For j = 1 the root split is a subset of the cuts in D_T(WX), even if a previous m occurs in W. For j = 2 no previous m can occur and the same binary cut formula applies. Thus an allowed cut contributes its ordinary product. The last-maximum restriction may remove it.

- If X ends in a unit L, only the cut directly before L can contribute. For W = PF the left factor is impossible by the prefix conclusion just proved. For W = F, if the penultimate child is a unit the left count is zero. If it is S and another unit child precedes S, the left count is zero by prefix exclusion for S. Otherwise the left factor is FS, so obtaining p forces T(FS) = p, and reduction for S applies.
- If X ends in S, write WX = Y G S with G the preceding unit. Here Y is nonempty and descends into G. Only the cut Y|GS can contribute. An earlier cut leaves a suffix forbidden by prefix exclusion for S. A later cut leaves a prefix forbidden either by the unit prefix fact or by prefix exclusion for S. For W = PF, Y ends in a unit with a preceding descent and T(Y) = 0. For W = F either Y is the single unit F or it too ends in a unit after a descent. Thus a count p requires T(GS) = p, and reduction for S applies.

This proves both assertions.

## Final doubled root

A double-occurrence target of count p ends in its doubled maximum, so write it Xnn with X nonempty, below n and double-occurrence. The number r of canonical hare blocks of X is at most three.

Here T(Xnn) = p > 1 implies δ(Xnn) ≥ 1, so δ(X) ≥ 0.

- For r = 1 the case H(X) = 1 would force X to be a tight double-occurrence word and thus a constant pair (a nonconstant unit at a doubled maximum has three unit children with descending boundaries, giving negative balance). A constant pair gives six, not a prime. Thus H(X) ≥ 2. Since X has even length at least two and is not an increasing pair, p ≥ 6+3b(X) ≥ 6+3(|X|−1) ≥ |X|+5.
- For r = 2 and blocks A,B, we have δ(A)+δ(B) ≥ 1. At least one count exceeds one, since unit balances are nonpositive. Here p = 3H(A)H(B)+b(A)H(B)+H(A)b(B). If neither block is an increasing pair, then p ≥ 6+|X|−1. If both are increasing pairs the product alone gives 12 for |X| = 4. If just one is an increasing pair, the other has even length at least two by parity. Its b value is at least one and receives weight two, compensating the single deficit. Thus p ≥ |X|+5 in all cases.
- For r = 3 the product of the three block counts is p. Write S for the prime child and F,L for the units. The required tortoise count is D_T(X). In order S,F,L the cut before L leaves an impossible left factor. In order F,S,L only FS|L can contribute, forcing T(FS) = p. In order F,L,S only F|LS can contribute by prefix exclusion for S, forcing T(LS) = p. In the last two cases reduction gives an admissible U with D_H(U) = T(U) = p. Since T(U) = p > 1, we have δ(U) ≥ 1 and H(U) ≥ 2. An increasing pair would give D_H(U) = 5 and T(U) = 2. Thus p = 2H(U)+b(U) ≥ 5+|U|, using the extra unit if H(U) = 2. This gives test 2.

The argument is a written proof for review. It does not assert a practical runtime for enumerating all profiles or independent verification.
