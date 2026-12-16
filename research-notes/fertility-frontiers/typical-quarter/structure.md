# Exact minimum defect after rearranging full nodes

**Rudik Rompich · proposed theorem for review**

The [initial two-sided census](inventory.md) used a necessary matching test and a sufficient construction. The two procedures need not agree. Here is a proposed exact replacement, including atoms of positive defect. The essential flexibility is that a single maximum appended to many hare blocks can reduce the tortoise defect of the whole prefix. Treating this as an operation confined to the last two blocks can lose valid offsets.

## 1. Data of a region

Use the [weak cut series](../round6/finite.md#1-leading-cut-data) $G=G^H$, and let $e(W)$ be the order of $G_W^T$, one less than the minimum number of consecutive positive tortoise pieces. All words below are nonempty and all multiplicities are at most two. Type $(a,r)$ of a nonconstant positive hare node records the length $a$ of its final maximum run and the number $r$ of maximal positive hare blocks before the run. A full node has type $(1,2)$ or $(2,3)$. Its series is the product of its child series, with a factor $C=1-u+u^2$ for $(2,3)$. A spare has type $(1,1),(2,1)$ or $(2,2)$.

Consider a forest with $R=1$ or $2$ maximal positive hare blocks. Descend through full nodes, stopping at the first spare or constant leaf on each branch. Call these stops atoms. Retain the multiset of atoms and the numbers $b,j$ of full binary and full ternary nodes. Repeat recursively below each spare, retaining its type. This is the **compressed description**. It allows arbitrary order and bracketing of the full joins at each level, with labels chosen afresh. The forest series is invariant, since
$$
 G=(u/z)^{R-1}C^j\prod_{i=1}^d G_i,\quad z=(1-u)^{-1},\qquad d=R+b+2j .
$$
Here $G_i$ are the atom series. A spare with prefix series $G$ has output $zS_1G$ if $a=1$, or $zS_2G+uz^2S_1G$ if $a=2$, where $S_k$ drops the first $k$ coefficients and shifts down. These are the [local identities](../round8/upper.md#1-local-computations). In particular every admissible rearrangement preserves all hare coefficients.

Each atom stores its minimum defect $e_i$, whether its terminal maximum is unique, and whether it is a **donor**. A donor is an atom of type $(1,1)$ whose nonempty prefix before that maximum admits defect zero. Every donor attains its own minimum zero with such a prefix. The two leaves have defect zero and neither is a donor. Only the singleton ends in a unique maximum among the leaves.

Put
$$
 E=\sum_i e_i,\qquad r=\#\{\text{unique terminal maxima among atoms}\},\qquad
 c=\#\{\text{donors}\},\qquad
 n=\min\left(c,\left\lfloor\frac{r+b}{2}\right\rfloor\right).
$$
Make one adjustment. **If $n>0$, $d-n=1$ and $r=n$, decrease $n$ by one.**

**Theorem.** Among realizations of this compressed description the least forest defect is
$$
 \boxed{e_*=\max(0,E+R-1+j-n).} \tag{1}
$$
For the forest immediately below a spare, its closure by one or two fresh maxima has minimum defect $(e_*-1)_+$. It supplies a donor exactly when the spare is $(1,1)$ and $e_*=0$. Thus the recursion starts at the constant leaves and also works when some intermediate words have zero tortoise count.

## 2. Necessity from the two trees

Take any realization $W$ of the forest, with defect $e$. Extend by $e$ successively larger fresh single maxima. The extended word is positive under tortoise by [the terminal defect identity](../round6/finite.md#1-leading-cut-data). Under hare, if $R=2$ the first fresh maximum joins the two blocks, and otherwise all new nodes are unary. If $R=2$ and $e=0$ we have a tortoise-positive word consisting of two hare blocks. In that case append one fresh maximum anyway. This is a tortoise lift on the entire word and we exclude it from the count below. In all cases we may use the interval lemma on a both-positive word retaining the given forest inside its hare tree.

Let $\delta$ be ascents minus descents. The number of tortoise lifts equals the balance of the extended word. Hence there are at most $\delta(W)+e$ complete lifts in the original atom intervals. For each spare atom $V$, the [interval lemma](../round8/upper.md#2-comparing-the-two-trees) and [its defect refinement](../round9/transfer.md#necessity) give at least $\delta(V)+e(V)$ complete lifts except in the loss case. A loss has exactly $\delta(V)-1$ lifts, is of type $(1,1)$, has a positive tortoise prefix, and its terminal maximum equals the letter immediately preceding $V$. This is a donor with $e_i=0$. Leaves have zero balance and zero defect. The atom intervals are disjoint. Each ternary full join costs one unit of balance, and the boundary between the two blocks when $R=2$ is a strict descent. Thus if $\ell$ is the number of losses,
$$
 \sum_i\delta(V_i)+E-\ell
 \le \delta(W)+e
 =\sum_i\delta(V_i)-j-(R-1)+e.
$$

Each loss needs a distinct predecessor ending with a single occurrence of the shared letter. This predecessor is the end of a different atom or the maximum of a full binary node, since the terminal run of a full ternary node is already doubled. An atom used as a loss cannot itself supply a predecessor as both occurrences are spent. No loss can start the whole word. Hence $\ell\le c$ and $2\ell\le r+b$. In the adjustment case $b\ge n$ and $d=n+1$ force $R=1,b=n,j=0$. The final binary maximum of the single tree cannot precede a loss. This removes one of exactly $2n$ potential single positions and forces $\ell\le n-1$ before adjustment. We conclude $\ell\le n$ with the adjusted definition, giving (1) as a lower bound.

## 3. Attainment by an ordered construction

For a current word, use the number $h_H$ of positive hare pieces in a minimum partition, and $h_T=1+e$ similarly. The following operations are enough.

* Placing a new block on a disjoint lower alphabet adds the corresponding piece counts in each mode. The boundary is forced.
* Appending one fresh maximum when $h_H\ge2$ replaces the final two positive hare blocks by a binary join, decreasing $h_H$ by one. Appending two copies when $h_H\ge3$ similarly makes a ternary join decreasing $h_H$ by two. In both cases $h_T$ becomes $\max(1,h_T-1)$. For the hare assertion, the last two or three blocks can be joined by the terminal rule. No earlier positive block can be included, even partially, because a positive interval before the terminal run cannot cross a forced boundary. Earlier boundaries therefore remain forced except the ones used in this join. Equivalently, for $a$ appended copies the series gains a factor $(z/u)^a C^{a-1}$ when the incoming hare order is at least $a$.
* If the current word ends in a unique maximum $m$, append a donor $Y m$ with its maximum identified with $m$. All other letters of the donor can be relabeled on a new lower alphabet. The new hare boundary is forced since $Y$ is nonempty and the maxima are separated. Thus $h_H$ increases by one. The [shared-maximum identity](../round6/finite.md#1-leading-cut-data) gives $G^T_{\rm new}=G^T_{\rm old}G^T_Y$, so $h_T$ is unchanged. This also works inside a package consisting of a single starter atom and a donor. A starter is an atom with a unique terminal maximum not used as one of the selected donors.

Choose $n$ donors. Use $s=\min(n,r-n)$ disjoint starter atoms to pair immediately with $s$ donors. Put $k=n-s$, so $0\le k\le b$. Start by concatenating those $s$ packages and all the remaining atoms except for the $k$ reserved donors, using disjoint descending alphabets between packages and separate atoms. Realize every atom at its minimum, and every selected donor with a positive prefix. At this point
$$
 h_H=d-k,\qquad h_T=d-n+E.
$$
If $k>0$, then $d-k\ge2$. Indeed $d-n\ge1$ since $2n\le r+b\le2d-1$. Equality $d-k=1$ would require $d-n=1$ and $s=0$, exactly the excluded case with no raw starter.

Now repeat $k$ times the following two operations. Append one fresh maximum to the **whole** word, then attach a reserved donor to that maximum. At each step $h_H$ returns to its previous value. The single maximum creates a binary full node and can be used exactly once for the next donor. Finish with $b-k$ single fresh maxima and $j$ doubled fresh maxima. There are always enough hare blocks since $d-k-(b-k)-2j=R\ge1$. There are no further increases of $h_T$ after the initial concatenation. The terminal operations give
$$
 h_T=\max(1,d-n+E-b-j)=\max(1,E+R+j-n).
$$
All newly identified letters have exactly two occurrences. This realizes (1). If the result is a prefix below a spare, close with its prescribed terminal run. The identity $e\mapsto(e-1)_+$ is nondecreasing, and a unique terminal maximum with positive prefix is obtained at a $(1,1)$ spare precisely when $e_*=0$. This closes the induction.

## 4. Implications for the offset algorithm

At $R=1$, the ordinary conditions for a positive realization are equivalently
$$
 c\ge E+j,\qquad r+b\ge2(E+j),
$$
with the single adjustment in Section 1 still required. Dropping $E$ would miss the repair cost. For any prime $p$, enumerate compressed descriptions with one root, $D=[u]G=p$, and $e_*=0$. Collect their nonzero $[u^2]G\bmod p$. The fresh lift identity gives exactly $S_p$. In particular a choice of labels that makes the tortoise mode fail does not by itself eliminate its series. One must minimize over assemblies. This statement classifies attainable **series** and offsets without claiming that every word of the same shape has minimum defect.

There is also a way to keep the earlier matrix computation. Use the [two-state convention](inventory.md#2-upper-sets-via-the-preceding-letter) with a change at spare nodes. Write $i_0$ for the best combined child score starting in state zero. Both incoming states give the same nonloss option at a spare. The rules are

| type | nonloss score | outgoing state | extra transition |
|---|---:|---:|---|
| $(1,1)$ | $\min(0,1+i_0)$ | 1 | $1\to0$ of score 1 if $i_0\ge0$ |
| $(2,1)$ | $\min(0,1+i_0)$ | 0 | none |
| $(2,2)$ | $\min(0,i_0)$ | 0 | none |

The [boundary argument of the interval lemma](../round8/upper.md#2-comparing-the-two-trees) shows why the reset is necessary. The preceding letter, if present, is at least the spare maximum. It cannot match any loss starting at the same position strictly inside the spare because all child letters are smaller. A loss at the spare itself still uses that preceding letter. These rules therefore retain every necessary upper certificate.

Conversely, within a fixed full region with input zero, any matrix path can have at most the adjusted $n$ extra transitions. Indeed each uses a unique outgoing 1 at the preceding position and leaves a 0, exactly the count in Section 2. By induction, each nonloss atom contributes at most $-e_i$ and each extra transition comes from a donor. The total path score through the $R$ roots, before adding any spare cap, is at most $n-E-j$. Closing a spare adds $2-R$ and caps at zero for a nonloss, giving at most $-(e_*-1)_+$. An extra transition at that enclosing spare requires $R=1$ and input-zero child score at least zero, so indeed requires a realizable donor. This proves the induction. At the outer single root a nonnegative input-zero score implies $e_*=0$, and the construction in Section 3 realizes the same series. A fixed uncompressed tree may have to be rearranged to realize that score.

For a calculation merging identical jets, trace the winning entry through its maximizing alternatives. Each parent transition requires just one path through its child or children. A reopened binary uses its stored open-pair entry in place of its closed score. Thus one can unroll an accepted entry into an actual formal tree, using separate copies of repeated child records. Jet truncation preserves the requested coefficients by [the order budget](inventory.md#4-truncation-pruning-and-checks). Pruning there cannot lose an actual successful path. The conclusion assumes exact arithmetic with an unreachable-state sentinel or genuine negative infinity.

## 5. Explicit witnesses and tests

The previous constructive rule can miss a valid prime offset. Use the atoms $1$, $12$, $443255166$, and one more donor listed below. There is one full binary and one full ternary node. The doubled spare $443255166$ has defect one. We have $E=1$, $r=3$, $c=2$, $n=2$, so (1) gives zero. Pair the singleton with $12$, place the doubled spare on a lower alphabet, append a fresh single maximum, share it with the remaining donor and finish with a fresh doubled maximum.

| Last donor | $H(W)$ | $D(W)$ | $[u^2]G_W$ | $T(W)$ | residue |
|---|---:|---:|---:|---:|---:|
| $21234$ | 126 | 1583 | 11359 | 4 | 278 |
| $331245$ | 154 | 2011 | 14962 | 2 | 885 |
| $2121334$ | 154 | 2039 | 15418 | 1 | 1145 |

The [verification output](structure_check.txt) includes the actual words $W$. Append a fresh maximum to each for the defining witness of the indicated offset. The [test program](structure_check.py) evaluates the two counts by direct recursion and the cut coefficients by summing over cuts. It also checks the necessary defect inequality for all normalized hare-positive words through length eight, the matching number by exhaustive legal postorders through 14 atoms, and the construction on 1,050 concrete forests including positive-defect cases. Run **python3 -B structure_check.py** from this folder. These checks support the formulas but cannot verify the general proof. Counting distinct residues asymptotically remains open.
