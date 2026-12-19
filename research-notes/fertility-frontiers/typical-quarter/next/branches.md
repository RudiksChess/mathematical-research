# Polynomial multiplicity of exact cut data on short, realizable trees

**Local research draft.** The exponent below is supported by a finite integer certificate. The result concerns genuinely realizable compressed trees, including tortoise feasibility. Primality and distinctness of whole cut series remain separate issues.

## 1. Statement

For a word over an ordered alphabet the two recursive maps send the empty word to itself and send $a m b$ to the concatenation $S(a)S(b)m$, splitting at the first maximum for hare and the last for tortoise. Let $H,T$ count input words giving a specified output. A positive word for a map has nonzero count under that map. A **donor** is a word $V=Yv$ with every multiplicity at most two, $v$ strictly larger than all letters of the nonempty prefix $Y$, and $H(Y)T(Y)>0$. Such a $V$ is positive for both maps. Define

$$
 G_W(u)=\sum_{k\ge0} u^k\sum_{W=B_0\cdots B_k}\prod_{i=0}^k H(B_i),
 \qquad H(W)=[u^0]G_W,\qquad D(W)=[u]G_W .
$$

Pieces may be empty. A letter-preserving map gives count one to the empty word. In particular $H(V)=D(Y)$ and $D(V)\equiv [u^2]G_Y\bmod H(V)$ by the fresh-maximum identity below.

**Theorem.** For every sufficiently large real $M$ there are $\gg M^{2+1/2000}$ donors of length $O(\log M)$ with $G_V(1/45)\le M$, distinguished even by the unordered compressed trees defined below. They can be chosen with bounded local labels and at most nine spare children at every vertex. Consequently some *exact* pair

$$
 (H(V),D(V))=(h,d),\qquad h\le M,\quad d\le45M
$$

occurs on $\gg M^{1/2000}$ different such trees. One may take $h\ge M^\kappa$ for a fixed $\kappa>0$.

The compression forgets letter names, the splitting of padding into individual leaves, the ordering of the children, the bracketing of full joins and all shared letters used to enforce positivity. Thus the multiplicity persists after eliminating these sources of repetition. This strengthens the [formal catalogue obstruction](../audit/pressure.md), which did not enforce tortoise feasibility. In particular the sum of $H(V)^{-2}$ over feasible donor codes diverges. This does **not** imply a lower bound for distinct prime offsets. The common $h$ can be composite, and some of these different trees may have identical series.

## 2. Word calculus and compression

Put $z=(1-u)^{-1}$, $C=1-u+u^2$ and $L(P)=z(P-P(0))/u$. All evaluations below converge for $0<u<1$ since for fixed $W$ at most $|W|$ pieces are nonempty and their positions give polynomial growth in $k$.

Every nonempty output ends in a maximum. For hare all copies of that maximum are terminal, by repeated first-maximum splitting. With $m$ above $W$, cutting the input at its $a$ maxima gives $H(Wm^a)=[u^a]G_W$. For tortoise the same input decomposition places a maximum after the second piece, then one after each later piece. For a terminal run of $a$ maxima only the first two input pieces can be nonempty. These claims include $a=1$ and follow by induction from the defining splits.

If no positive interval can cross a boundary between two words, weak cuts multiply with an extra factor $u/z$. Indeed remove trailing empty slots on the left and make one compulsory cut before the right slots. This applies in particular on descending disjoint alphabets. For a fresh terminal maximum the whole hare series is $L(G_W)$. In a weak cut separate the trailing empty pieces, then replace the piece ending in $m$ by the two pieces in its inverse rule. This introduces one cut, with the trailing empty pieces supplying the factor $z$. Two terminal maxima give $L(C L(G_W))$. To see this, let $S_jP=\sum_{i\ge0}[u^{i+j}]P\,u^i$. With both in one piece their inverse rule adds two cuts, giving $z S_2G_W$. In different pieces the later one is a singleton since separated maxima are forbidden. Its placement and the empty slots give $u z^2 S_1 G_W$. The sum is the claimed operator.

A positive hare block with terminal run of size $a\in\{1,2\}$ is a constant leaf if the prefix is empty. Otherwise partition that prefix into the fewest positive hare blocks, say $r$ of them. In our construction the boundaries in that partition admit no crossing by positive hare intervals. Thus they are forced, and $r\le a+1$. We call the vertex full for $r=a+1$ and spare otherwise. The three spare types are $(1,1),(2,1),(2,2)$. The series of a leaf of length one or two is $z^2$ or $z^3$. A full binary join multiplies the two series. A full ternary join multiplies the three series and $C$. Substitute the compulsory factors $(u/z)^{r-1}$ into the two terminal formulas to check these assertions.

In the forest under a spare, descend through full joins to the first spares and leaves on each branch. Suppose these are $d$ spare children with series $G_i$ and constant leaves giving the factor $z^n$. Let $j$ count the full ternary joins, plus one for a spare of type $(2,2)$. The compressed code keeps the multiset of child codes, $n,j$ and the mode in

$$
 P=z^n C^j\prod_{i=1}^d G_i,\qquad
 G=L(P)\quad\text{or}\quad G=L(C L(P)).
$$

The second mode means $(2,1)$. For $(2,2)$ the prefix contributes a compulsory $u/z$ and the first of the two terminal operators cancels it, giving the first mode with the extra $C$. The code determines $G$ recursively. We construct first-mode codes with $(2,2)$ precisely at equality $2j=d+\lfloor n/2\rfloor$.

## 3. A constructive 16-state rule

A state $0$ certifies a donor. A state $k\in\{1,\ldots,15\}$ certifies a hare-positive word partitionable into at most $k$ tortoise-positive pieces. A donor itself takes one piece. No optimality of an assigned state is needed.

Choose $0\le d\le9$, $n\in\{0,2,3,\ldots,119\}$ and $m=d+\lfloor n/2\rfloor>0$. Use $\lfloor n/2\rfloor$ constant leaves of which $n\bmod 2$ are doubled. Choose $0\le2j\le m$. Put $a=\mathbf 1_{2j=m}$. There are $R_0=1+a$ forest roots, $j-a$ ternary joins and $b=m-1-2j+a$ binary joins. The first mode closes the forest by $1+a$ fresh identical maxima. The second, allowed only for $a=0$, closes it by two. Omit the second mode at $d=0,n=2$.

Let $l$ be the number of donor children and $E$ the sum of $k-1$ over the other children. Among the $m$ atoms, designate as unique-maximum starters the donors and all singleton leaves. Their number is $r=l+\lfloor n/2\rfloor-(n\bmod2)$. Set
$$
 t=\min(l,\lfloor(r+b)/2\rfloor).
$$
If $t>0$, $m-t=1$ and $r=t$, decrease $t$ by one. The assigned state in the first mode is $\max(a,E+j-t)$, and in the second it is $\max(1,E+j-t)$. Discard states above 15. This is a sufficient rule using only the constructive direction of the [packing idea](../structure.md).

**Proof of feasibility.** Appending a fresh single or doubled maximum to the whole current word reduces a partition into $q$ positive tortoise pieces to at most $\max(1,q-1)$ pieces, by joining the last two, or the only one, under those maxima. For hare, whenever there are at least $a'+1$ forced blocks, appending $a'\in\{1,2\}$ copies of a fresh maximum joins the last $a'+1$ blocks by a full vertex. Earlier boundaries remain forced. Indeed a crossing positive interval reaching the new terminal run would require more than $a'+1$ positive pieces before that run, and a crossing interval missing the run was already excluded.

There is one additional operation. When the current word ends in its unique maximum $v$, append a donor $Yv$, placing its other letters on a new lower alphabet. No hare-positive interval crosses this boundary since it would end below the first $v$ or have separated maxima. For tortoise, the final positive piece $Av$ of the old partition can be extended to $AvYv$. If an input for $Av$ is $BvD$, append another $v$ and any input for $Y$ to that input. Last-maximum splitting gives $AvYv$. Thus no extra tortoise piece is needed.

Choose $t$ donors to attach this way. Pair $s=\min(t,r-t)$ of them with distinct unused starter atoms. Reserve the other $k=t-s\le b$ donors. Concatenate the $s$ pairs and all unused, unreserved atoms on descending disjoint alphabets. This starts with $m-k$ forced hare blocks and at most $m-t+E$ tortoise pieces. When $k>0$ there are at least two hare blocks. Indeed $2t\le r+b\le2m-1$, and $m-k=1$ would require $m-t=1,s=0,r=t$, excluded by the adjustment.

Repeat $k$ times a single fresh maximum followed by attachment of one reserved donor. These steps maintain the number of hare blocks. Then append $b-k$ fresh singles and $j-a$ fresh doubles, ending at $R_0$ blocks. All these joins have the required arity since each step leaves at least one block. The number of tortoise pieces is now at most
$$
 \max(1,m-t+E-b-(j-a))=\max(1,1+E+j-t).
$$
The final spare closure reduces the number once more, bounded below by one. At $a=0$ in the first mode with $E+j-t\le0$ the prefix was positive for both maps, giving a donor. This proves the assignments. Every shared letter was used exactly twice. The forced boundaries ensure that reading the resulting hare tree and compressing it recovers the chosen code. In particular two different codes cannot represent the very same word.

## 4. A finite mass certificate

Evaluate at $u_*=1/45$, so $z_*=45/44$, $C_*=1-u_*+u_*^2$ and $R=u_*/z_*=44/2025$. Write $g=G(u_*)$, $\sigma=2+1/2000$, $\rho=199/200$. A first-mode code has
$$
 g=(q-h)/R,\qquad q=z_*^n C_*^j\prod_i g_i,\quad h=\prod_i H_i .
$$
Its mass $g^{-\sigma}$ is at least $(R/q)^\sigma$, called its basic charge. For the second mode take zero basic charge. The elementary integer inequalities
$$
 (199/200)^{2000}\cdot20000<1,\qquad z_*^{119}/R<20000
$$
show that each first-mode basic charge dominates
$$
 \rho(Rz_*^{-n}C_*^{-j})^2\prod_i g_i^{-\sigma}.
$$
On a tree with $g\le20000$, actual mass minus basic charge is at least
$$
 \rho\big(g^{-2}-\mathbf 1_{\rm first}(R/q)^2\big).
$$
Indeed $(R/q)g\le1$ for a first-mode tree and $g^{-1/2000}\ge\rho$.

Take the finite seed family $\mathcal F$ of [branches.py](branches.py). It contains 160,128 trees with $H\le700$ and $g\le20000$, closed under children. For each state $i$ let $c_i$ be the sum over seed trees of that state of the last displayed lower difference, rounded down as in the script. The integers $\lfloor 10^6 c_i\rfloor$ are

    973337 653881 221514 126728 79607 52717 36142 25391
    18171 13171 9639 7119 5312 4006 3042 2325

Build the next finite family by retaining $\mathcal F$ and taking all admissible first-mode roots on multisets of children in the preceding family. Start with $\mathcal F$. The families increase, and the seeds' children are already available at every stage. For a vector $x$ of preceding lower mass bounds, the next mass at state $i$ is bounded below by
$$
 c_i+\sum_{d,n,j,l}\frac{\rho(Rz_*^{-n}C_*^{-j})^2 x_0^l}{l!(d-l)!}
  \sum_{\substack{E\ge0\\\max(a,E+j-t)=i}}
 [s^E]\left(\sum_{k=1}^{15}x_k s^{k-1}\right)^{d-l}.
$$
Use the ranges of §3 and $0\le l\le d$. Summing ordered lists of the donors and remaining children separately and dividing by the factorials counts every multiset with a factor at most one. This uses only the basic charge and leaves room for the extra $c_i$ even when a seed is counted. Second-mode roots occur only among seeds. Starting at $x=0$, the certificate gives $x_0>2300$ at iteration 46. Since $2300\rho R^2>1$, this supplies a finite donor alphabet $\mathcal A$ with
$$
 \sum_{A\in\mathcal A}(g_A/R)^{-\sigma}>1 .
$$

**Reproduction details.** Run **python3 -B branches.py**. The seed enumeration processes the empty multiset first and then designates the last child in insertion order, enumerating the remaining children in nondecreasing order up to that child. Thus no multiset occurs twice. Each admitted spare has count at least twice the product of the child counts, by $D_i/H_i\ge2$, the allowed $j$, and, for a second mode, $[u^2]P\ge[u]P$ by appending an empty piece. A child of count $h$ keeps $2+2\lfloor\log_2(700/h)\rfloor$ coefficients, enough for either parent operation since each $L$ consumes one order. This enumeration only has to produce a subset. Omitting other trees cannot increase the lower bound.

All evaluations in the seed enumeration are enclosed by integers in units of $10^{-40}$. Products and positive scalar divisions round outward. Subtraction of the constant coefficient uses its exact value. The lower rebate uses the upper endpoint of $g$ and the lower endpoint of $q$. The total by state before the factor $\rho$ is rounded down to millionths. The recurrence groups its constants by $l,d-l,a,j-t$ and rounds every positive term and product downward. Debt degrees above $14+1+9$ may be ignored because $t\le9$ and states above 15 are dropped. There is no floating-point calculation. As a separate check, the script unpacks 568 small examples using children of states zero, one and two. It independently counts preimages by recursive inversion and compares the first three series coefficients, the asserted tortoise partition bound, the donor prefix condition and the multiplicity cap.

## 5. A spine with many possible sides

Fix a donor $P_0$ with larger count than every letter of $\mathcal A$. It may be made by repeated fresh single lifts starting at a singleton, each at least doubling the count by the two end cuts. At every step choose $A\in\mathcal A$. Join the previous donor and $A$ on descending disjoint alphabets by a full binary join, then append one fresh maximum. The result is a donor, of series $L(G_{\rm old}G_A)$, so
$$
 g_{\rm new}\le g_{\rm old}\,w_A,\qquad w_A=g_A/R>1 .
$$
Distinct lists give distinct compressed trees. The two children at the new root are unordered but the one with larger count is always the preceding spine. The count increases strictly at each step, so one can stop precisely at the prescribed base.

Sample the letters independently with probabilities proportional to $w_A^{-\sigma}$. Stop the product of the weights the first time it exceeds $M/(g_{P_0}\max_A w_A)$. It is then at most $M/g_{P_0}$. Every stopped list has probability $O(M^{-\sigma})$ by the strict mass inequality. Their total probability is one, giving the claimed lower count. The number of steps is bounded above and below by constant multiples of $\log M$ and each adds bounded length. The doubling at each step gives the lower bound for $h$. Finally $H\le g$ and $D\le45g$ by coefficient positivity, proving the collision statement by the pigeonhole principle.

The construction does not contradict the bounded branching-depth result. A large side atom can be attached at every step, and each such attachment adds a branch on the long spine. The obstruction here concerns counting compressed codes before testing prime output or identifying equal cut data. No conclusion about the typical quarter follows from multiplicity alone.

Developed with OpenAI Codex. This draft has no independent review.
