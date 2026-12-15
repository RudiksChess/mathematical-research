# The thirteen row by reduction to six letters

**Proposition for review.** On double-occurrence targets, H = 13 gives exactly T ∈ {0,1,2,4,6,7}. This excludes (13,13). The general-length argument reduces to a finite verification on six **positions**, not a finite cutoff on target length.

The proof uses the canonical-cut identities and local accounting of the [eleven-row note](../round2/eleven.md), and the prefix and crossing arguments of the [five-row note](../five.md). Write b(W) = N₂(W) for the sum of products of hare counts over interior cuts. Words have multiplicities at most two. A tight word is nonempty with H = 1 and δ = 0, where δ counts ascents minus descents. The balance estimates are H ≥ 2^δ on positive words and T > 1 ⇒ δ ≥ 1.

## Refining the local list

Let L be tight. If b(L) ≤ 3 then its length is b(L)+1. This follows from the eleven-row list up to two. At three the root is single with two tight blocks of b values zero and one, so the length is four.

Let P have H = 2 and δ = 1. By that list P is an increasing pair with b = 1 or P has a single maximum over two blocks, one P' of the same type and one tight L, with

    b(P) = 4 + b(P') + 2b(L).

Thus b(P) is odd and the possibilities up to nine are

| b(P) | 1 | 5 | 7 | 9 |
|---|---|---|---|---|
| length | 2 | 4 | 5 | 6 |

At nine the inner b values for P', L are (1,2) or (5,0). Each proper or full nonempty prefix of P has balance at most one by induction, using the tight prefix bound, descending boundary and final ascent.

At δ ≥ 1 the following exclusions hold.

* At H = 3, b = 3 or b ≥ 9. Indeed δ = 1, and the only case to strengthen in the earlier list is the single maximum over two blocks. Its count-three child has balance one and b ≥ 3. Thus the parent's b is at least 6+3.
* At H = 4, b cannot equal five. For a single maximum over one block U the count forces H(U) = 1, b(U) = 2. The block is tight, hence length three, with N₃(U) = 1. Thus b = 1+4+1 = 6. Two blocks under a single maximum yield b ≥ 8. A double maximum over one block gives three for a singleton and at least six otherwise. Two blocks with product one have insufficient balance, and product two or higher costs at least six. Three blocks give b ≥ 12.
* At H = 5, b cannot equal three. A single maximum over one block U requires (H(U),b(U)) = (1,3) or (2,1), giving b ≥ H(U)+2b(U) ≥ 4. Two blocks yield b ≥ 10. The double maximum cases are excluded by the same estimates as for four.

## High words

Call Q high if H(Q) = 13 and δ(Q) ≥ 2. By induction all high words have balance two and are exactly of one of the following necessary forms.

1. A core Q = Pm with m fresh maximum, H(P) = 2, δ(P) = 1, b(P) = 9 and |P| = 6.
2. A single maximum over two canonical blocks, one high and one tight, in either order.

Indeed, for a doubled maximum over one block U, the count 3H(U)+3b(U)+N₃(U) = 13 and b(U) ≥ H(U)/2 for length at least two force H(U) ≤ 2 (a singleton has count one). Balance forces H(U) = 2 and δ(U) = 1, then b(U) ≤ 2 gives the increasing pair, yielding only nine. For two blocks the product must be at least four by balance, and at most four by the count. The required additional contribution b(A)H(B)+H(A)b(B) = 1 is impossible. At least one H value is greater than one, so its b contributes at least half of the product. At three blocks the counts are 13,1,1 by primality. A sum of balances at least three requires a shorter high word of balance at least three, impossible by induction.

For a single maximum over two blocks, the product 13 likewise forces one shorter high word and one tight word by induction. For a single maximum over one block U the equation 2H(U)+b(U) = 13 forces 2 ≤ H(U) ≤ 5 by balance and b(U) ≥ H(U)/2. Counts three through five were excluded above, leaving precisely the core condition.

## Crossing at the high word

The finite computation below gives T(P) ∈ {2,4,6} for every core. Since prefixes of P have balance at most one, no proper prefix of a core reaches two. As for five, all high words have prefix balance at most two, with balance-two prefixes themselves high and obtained by repeatedly removing a final tight block and maximum when the high child is first.

If F is tight and H(FQ) = 0 for a core Q = Pm, then max F ≥ m by considering the cut F|P. For W = F or W = RF where R is nonempty and ends above the first letter of F, T(WQ) > 0 forces F to end in m. Then the separated-maximum rule gives T(WQ) = T(W)T(P), which belongs to {0,2,4,6} for W = F and is zero for W = RF by the tortoise prefix bound.

These base cases give the same conclusions for all high Q by the two wrapper steps of the five-row crossing proof. The stronger discrete set survives because each step leaves **at most one** possible positive binary cut, of weight equal to a shorter crossing count times a tight count (zero or one). The restriction on cuts from the last maximum can exclude that cut, giving zero. As in the five-row argument, when stripping a high-first wrapper from Q the zero condition H(FQ) = 0 passes to its high child by trying the cut just before the tight block.

## Doubled root

Assume H(Xnn) = 13 and T(Xnn) > 1. X is nonempty and double-occurrence, and δ(Xnn) ≥ 1.

* One block forces H(X) ≤ 2 as before. At two, b(X) ≤ 2 forces an increasing pair. Under a single maximum every other count-two word has b ≥ 4, and under a doubled maximum b ≥ 6. An increasing pair is not double-occurrence. At one X is tight. A tight double-occurrence word must be a constant pair, because a nonconstant tight word requires a single maximum, and a constant pair gives H(Xnn) = 6.
* Two blocks A,B force product two or three. Product one is excluded by balance and four by the same derivative bound as above. One block has the non-unit count and balance one, the other is tight. For product three the required b contribution is four, impossible since b at count three is three or at least nine, and the tight contribution is a multiple of three. For product two one needs b(P)+2b(L) = 7. The possible pairs are (1,3), (5,1), (7,0). The lengths from the local list sum to six in each case. Thus X has length six, H(X) = 0, b(X) = 2, δ(X) = 0. The finite computation gives T(Xnn) ∈ {2,7}.
* Three blocks of product thirteen and balance sum at least two force one high word and two tight words, by the high classification and H ≥ 2^δ. As in the five-row final split, the high block cannot be first by the tortoise prefix bound. If middle, only the cut before the last block can contribute. If last, only the cut after the first block can contribute. In either case the count is in {0,2,4,6} by crossing and tightness.

## Finite cases and witnesses

Run `python3 check_thirteen.py`. The program generates every normalized word with multiplicities at most two through length six, grouping by ordered multiplicities and permuting the resulting multisets. Ranking letters increasingly preserves the maps. It computes H and T by **forward** stack passes on each input and b by summing against those histograms. Of 3,690 length-six words, the 82 core prefixes P give T(P) = 2,4,6 with frequencies 67,5,10 respectively. The four normalized double-occurrence X meeting the two-block filters give T(Xnn) = 2,7 twice each, by the binary tortoise cut formula. These filters may include superfluous targets, which cannot invalidate the upper bound.

For attainment the same program checks the following words by binary inverse recursion and verifies double occurrence.

| w | H | T |
|---|---:|---:|
| 121433554266 | 13 | 0 |
| 531322445166 | 13 | 1 |
| 13221344 | 13 | 2 |
| 63234256411577 | 13 | 4 |
| 63232456411577 | 13 | 6 |
| 21132344 | 13 | 7 |

The proposition uses a small computer-assisted case check. It is pending independent review. No Lean verification or priority claim is made.
