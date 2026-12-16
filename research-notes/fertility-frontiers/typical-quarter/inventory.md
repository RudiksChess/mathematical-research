# Finite bounds for the entire prime offset set

**Rudik Rompich · proof draft for review**

This is a two-sided calculation for the actual $S_p$ of [the transfer](transfer.md). Previous path censuses only constructed subsets. For each prime $p\le512$ the [program](inventory.py) gives the same lower and upper **sets**, including the empty sets at 3 and 7. [Table](inventory.txt). The upper argument uses the interval lemma below, so exactness is subject to review of that argument and the implementation.

## 1. Which data matter?

Use $G_Y=\sum C_j^H(Y)u^j$ from [the cut identities](../round6/finite.md#1-leading-cut-data). The first three entries are $H,D,E$. Put $z=1/(1-u)$, $L(A)=z(A-A(0))/u$, $C(A)=(1-u+u^2)A$. For a nonempty hare-positive prefix $Y$, the fresh maximum gives $H(Yv)=D(Y)$ and $D(Yv)=D(Y)+E(Y)$. Thus at $D=p$ we need just the nonzero $E\bmod p$ from tortoise-positive prefixes.

A positive hare node ends in $a=1,2$ maxima. Its preceding part has $r$ maximal positive blocks. Write $A,B,F$ for their series. [The local table](../round8/upper.md#1-local-computations) expressed in $G$ is

| $(a,r)$ | result | balance increment |
|---|---|---|
| $(1,1)$ | $L(A)$ | 1 |
| $(2,1)$ | $L(C(L(A)))$ | 1 |
| $(1,2)$ | $AB$ | 0 |
| $(2,2)$ | $L(C(AB))$ | 0 |
| $(2,3)$ | $C(ABF)$ | $-1$ |

Leaves have $G=z^2,z^3$ for a singleton or double. Balance $\delta$ counts strict ascents minus strict descents. The upper calculation contains all canonical trees. For the lower calculation it suffices to use forced boundaries, for which the same formulas follow from the cut identities.

## 2. Upper sets via the preceding letter

Fix a full positive prefix $Y$ under both rules. For a hare node $V$ let $l(V)$ count tortoise lifts of $Y$ completely contained in its interval and put $b(V)=\delta(V)-l(V)$. A lift is the node for appending one unique maximum to an already positive nonempty tortoise target. The [tortoise balance identity](../round8/upper.md#2-comparing-the-two-trees) gives $b(Y)=0$. By disjointness, $b(V)$ is at most the sum of the child bounds plus the indicated increment.

For the three spare types $(1,1),(2,1),(2,2)$ use the [interval lemma and its equality case](../round9/inverse.md#1-four-levels-of-the-two-trees). They give $b\le0$ except possibly for a **loss**, a $(1,1)$ node with $b=1$ whose final maximum equals the letter immediately before the node. In that case both copies of that maximum have been used. No loss in its child starting at the same position can use this preceding letter, since the child's maximum is smaller.

The matrix for a block has rows and columns indexed by 0 and 1. State 1 permits the preceding letter to be used by a loss starting here. State 0 forbids this. For the outgoing state the preceding letter is now the last letter of this block. A doubled terminal maximum or a maximum already used in a loss at this node must output 0. Otherwise permit 1. This relaxation can allow more matches than an actual word. The root starts at 0. A singleton outputs 1 and a doubled leaf outputs 0, with value zero in either incoming row.

Entries bound $b$ from above. For sequential children take the maximum over the intermediate state of the sum of the entries. Keep the entrywise maximum across alternatives. For a child matrix or a sequence of child matrices let $i_0,i_1$ be the two row maxima. Apply the following rules.

* $(1,1)$ without a loss outputs 1 at value $\min(0,1+i_s)$ for input $s$. A loss requires input 1, uses child input 0 and outputs 0 at value at most $\min(1,1+i_0)$.
* $(2,1)$ outputs 0 with $\min(0,1+i_s)$. Type $(2,2)$ outputs 0 with $\min(0,i_s)$.
* $(1,2)$ outputs 1 with $i_s$. Type $(2,3)$ outputs 0 with $i_s-1$.

Induction gives a bound on the actual $b$ along the actual choices of losses. In particular a row-zero maximum below zero excludes the prefix. The distinction between the outputs of a loss and an ordinary unique maximum matters. Letting a loss immediately supply the next loss would require three copies of a letter. Dropping that distinction leaves the extra candidate $206\bmod349$ in the calculation through 512.

## 3. Lower sets via words of nonzero defect

Write $e$ for one less than the minimum number of positive tortoise pieces, i.e. the order of the tortoise cut series at zero. We store minimum **attained** defects for the following separate choices. The witnesses may differ between fields.

* Any realization, and separately a realization ending in a unique maximum.
* The prefix after deleting a unique maximum, requiring the prefix nonempty.
* For a series represented by a binary join, the concatenation of the two children before appending the join maximum.

A missing option has infinite cost. Appending one or two fresh maxima changes $e$ to $\max(0,e-1)$ by the [terminal identities](../round6/finite.md#1-leading-cut-data). This gives the unary rows. To open a pair $A,B$ on descending disjoint alphabets the defect is $e_A+e_B+1$. There is another option. Identify the unique last maximum of the first word with the unique last maximum of the second word, whose prefix must be nonempty. Keep all other labels disjoint below the shared maximum. The hare boundary is still forced because the two maxima are separated. The [repeated maximum identity, equation (4)](../round6/finite.md#1-leading-cut-data) gives defect equal to the first word's defect plus the second prefix's defect. Try both orders. Take the least of the three costs and call it $g$.

Appending one or two fresh maxima to this open pair gives $\max(0,g-1)$. A binary join with a single maximum also stores $g$ as both its prefix and open-pair option. To form a triple, reopen a binary join and take a third word on a lower disjoint alphabet. The defect after appending the two fresh maxima is $g+e_{\rm third}$. These operations preserve the cap of two. Thus zero defect certifies actual realizability without requiring positive tortoise counts at intermediate steps.

## 4. Truncation, pruning and checks

Process by increasing $D\le N$. For nonempty positive words $D\ge2H$ and $E\ge D$ by whole-word placements and appending an empty slot. Writing $x=H_A,y=H_B$, the binary product has $D_{AB}=xD_B+yD_A$. The triple has $D_{ABF}=H_F D_{AB}+xy(D_F-H_F)$, where the left subscript denotes the closed triple. It exceeds the partial binary score. Thus the product of the first two factors can always be stored as a binary join before reopening it. Both orders of a pair are included. For a triple the two possible choices of which argument to reopen include every ordered triple as its first two children and its third.

Each spare operation at least doubles every child $D$. The unary formulas give $D+E$ and $D+E+C_3^H$, and $(2,2)$ gives $[u^2]AB\ge D_A D_B$. They consume at most two Taylor orders. Full operations consume none. Hence $3+2\lfloor\log_2(N/D)\rfloor$ coefficients suffice, including the constant. For the loop over earlier $B$, group them by $y=H_B$ and within each group by increasing $D_B$. Then $D_{AB}-xy=yD_A+x(D_B-y)$ grows with $D_B$, is at least $yD_A+x$, and lower bounds all relevant new scores. For $(2,2)$ this follows from $E_{AB}\ge D_{AB}$ since $E_A\ge D_A$ and $E_B\ge D_B$. Its $D$ is even at least $2(D_{AB}-xy)$ by $D_A D_B\ge yD_A+xD_B$. This justifies the early exits.

A node with best available balance below $-\lfloor\log_2(N/D)\rfloor$ may be pruned for the upper computation. Indeed the balance of each sibling is at most $\log_2 H_{\rm sibling}$ by induction from the table, since a positive increment at least doubles the product of child counts. Total available gain going to the root is at most $\log_2(D_{\rm root}/D)$, as the parent $D$ dominates the child's $D$ times the product of sibling counts, with an additional factor two for either unary operation. The same argument applies when grouping the first two children of a triple into a temporary binary product, since the last child costs at least its own count as a factor and the triple loses a unit of balance. Pruning cannot introduce a spurious lower witness. An impossible transition uses a large negative sentinel in the program. Any contribution involving it stays negative at these cutoffs, since the total positive gain is bounded by the number of nodes, less than $2N$ by the spare length bound after adding a fresh maximum.

Merged records have a common truncated series. Each separate lower field retains an actual witness for that truncation, since the required coefficients depend only on the stored data. The upper fields may be maximized independently. At the last step compare actual sets, with the lower required to be contained in the upper. Independently the program checks every eligible normalized prefix through length eight with prime score in range and nonzero offset against the upper set using the direct cut recurrence. The test does not enumerate all words through length $2N$. As a separate comparison, restricting [the Round 18 histories](../round18/energy.py) to $Y=512$ gives 1,027 offsets on primes above ten, all included among the 2,178 attained pairs in that range. [The data file](offsets.csv) records both sets, including the two additional pairs at primes through ten.

## 5. An exact packing rule for a restricted family

Here is a useful structural consequence independent of the numerical cutoff. Fix a full region with $b$ binary and $j$ ternary full nodes, hence $d=1+b+2j$ terminal atoms, each a constant leaf or a spare. Fix their hare trees but allow rearrangement and relabeling. Suppose each atom has a positive realization for both maps. Among them let $r$ have a unique terminal maximum. Let $c$ of those be type $(1,1)$ admitting a positive tortoise prefix after deleting the maximum, with the same hare tree.

**Claim.** Such a region can itself be positive under both rules for some assembly exactly when
$$
 c\ge j,\qquad r+b\ge2j.
$$
Every assembly has the same hare series, $(1-u+u^2)^j$ times the product of the atom series.

Necessity follows by applying the upper argument to the whole region. There must be at least $j$ losses at spare atoms, since all other atom balances after subtracting lifts are at most zero. The equality case of the interval lemma gives a positive tortoise prefix at each loss. Each loss needs a different preceding unique terminal maximum from an atom or a full binary node. A preceding maximum that was itself a loss is unavailable. This consumes two distinct unique positions per loss.

For sufficiency select $j$ donors of the indicated type. If $r<2j$, let $k=2j-r$, otherwise set $k=0$. We have $k\le b$ and there are at least $2k$ doubled atoms when $k>0$, since $d-r=1+b+k$. Use $k$ binary joins on disjoint pairs of these to make $k$ more unique starters. Now assign one distinct unique starter outside the selected donors to each donor. There is at least one unused word because $d-k-2j=1+b-k$. Begin with one unused word as accumulator. At each of $j$ steps take the shared-maximum pair of starter and donor, followed by the accumulator on a lower alphabet, and close the triple. Section 3 gives zero defect throughout. Finish by $b-k$ ordinary binary joins with the remaining words. This proves the claim. Regions containing atoms that require repair are outside this rule.
