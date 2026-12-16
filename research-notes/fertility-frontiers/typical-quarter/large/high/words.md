# A forward test and a second proof of the donor construction

**Rudik Rompich · internal audit**

I found no counterexample to the [five-projection argument](../projections/README.md) under its stated hypotheses. I did find one to weakening a hypothesis. It matters that the word before the terminal maximum has positive tortoise count. Below I rederive the local change using partitions into nonempty pieces, independently of the weak-cut table, and separate the finite statement from the asymptotic inputs.

## 1. The two transformations

Use the [word conventions](../../../../../publications/prime-rows/main.tex) with at most two copies of each letter. Put $W=Ym$, where $Y$ is nonempty and positive for both maps, $t<\min Y\le\max Y<m<M$, and take
$$
 U=WttM,\qquad V=mW t MM.
$$
Write $P_B(v)=\sum_{k\ge1}p_k(B)v^{k-1}$ for a nonempty word $B$. Here $p_k(B)$ is the sum of products of hare counts over decompositions into $k$ **nonempty** consecutive pieces. Every such partition admits $\binom{j+1}{k}$ placements among $j+1$ slots by inserting empty pieces, each of count one. Thus the weak series is
$$
 G_B(u)=z^2 P_B(uz),\qquad z=(1-u)^{-1}.
$$

A hare output ends with all copies of its maximum. This follows by splitting an input at the first occurrence of its maximum and applying the same observation on the right. In $Wtt$ no positive factor can cross the descent to $t$. In $mWt$ no positive factor can cross either boundary. One that started with the initial $m$ and continued into $W$ would end below $m$ or contain separated copies of $m$. Consequently
$$
 P_{Wtt}(v)=v P_W(v)(1+v),\qquad P_{mWt}=v^2 P_W.
$$
Here $P_{tt}=1+v$ and $P_m=P_t=1$.

Consider appending $M$ to a prefix $B$ with every positive partition having $k\ge2$ pieces. In a partition of $BM$ the final piece ends in $M$. Removing $M$ splits its preimage into two parts on opposite sides of this fresh maximum, with the two resulting outputs in order. Either part may be empty. If $r$ parts are nonempty, these are the last $r$ pieces of the partition of $B$ and there are $\binom2r$ ways to assign them to the slots. This is reversible on preimages. The number of pieces changes by $1-r$, so the multiplier on $P_B$ is
$$
 \sum_{r=0}^2\binom2r v^{1-r}=(1+v)^2/v.
$$
For a terminal $MM$ and $k\ge3$, the two maxima are in the same piece or the second is a singleton piece. In the first case splitting the input at both copies gives three ordered slots. The multiplier is $(1+v)^3/v^2$. In the second case the preceding calculation for one maximum gains an extra singleton, giving multiplier $(1+v)^2$. The lower bounds on $k$ ensure all stated choices of $r$ are valid.

Applying these rules gives
$$
 P_U=(1+v)^3 P_W,\qquad
 P_V=(1+v)^2(1+v+v^2) P_W .
$$
As $1+uz=z$, this gives $G_U=z^3G_W$ and $G_V=(1+u^2 z)G_U$. Before removing the terminal run, the maximal positive blocks in the two constructions are exactly $(W,tt)$ and $(m,W,t)$. The new roots are full. All new blocks other than $W$ are constant leaves, so the entire spare subtree of $W$ survives. Only its previously unique $m$ gains an extra occurrence.

The tortoise identity is more restrictive. Splitting a tortoise input at both occurrences of its maximum $x$ gives the output form $A B x C x$ with the preimages for $A,B,C$ independent. Therefore $T(mY m)=T(Y)$, since the first $m$ is initial, and $T(BMM)=T(BM)$ for $B$ below $M$, since $C$ is empty. For the single terminal $M$, the descent to a new minimum forces the split into the two blocks, giving
$$
 T(U)=T(W)>0,\qquad T(V)=T(mY m)=T(Y)>0.
$$
After joining the five blocks by full binary joins on descending alphabets, padding by any remaining exponent $s-15\ge2$ and appending a fresh maximum, the prefix still has both counts positive. The transformed product has coefficients $b,p,E_0+jb$ for $j$ choices of $V$ instead of $U$. For the [offset definition](../../transfer.md), appending the fresh maximum gives count $p$ and binary sum $p+E_0+jb$. For instance, cutting the lifted word in two either puts the whole word on the left or leaves the maximum in the right piece, which contributes the three-slot sum before the lift.

## 2. An actual failure if the prefix requirement is relaxed

Take $Y=32144$. Direct forward enumeration gives

| Word | $H$ | $T$ |
|---|---:|---:|
| $32144$ | 1 | 0 |
| $321445$ | 5 | 1 |
| $5321445066$ | 5 | 0 |

Thus a both-positive word with a fresh last letter, even of prime hare count, need not allow this operation. The five-pool labels avoid this example because their last step lifts a both-positive shifted product.

[The independent program](words.py) pushes each distinct input arrangement through the two forward stack maps. It enumerates all cuts by masks and uses only those forward histograms as the source of inverse counts. It does not import project recurrences. Among the 82 normalized nonempty prefixes of lengths at most four with multiplicities at most two, 21 were eligible. For all 21, the two complete polynomial identities and the tortoise counts held. It also checks the failure above. The [record](words.txt) can be reproduced from this directory by running `python3 -B words.py | diff -u words.txt -`.

## 3. Other potential failure points

* **Direction multiplicity.** Factorization into five disjoint prime pools is unique. At a hit $p$, reduction modulo each factor $h$ of $b$ determines $d_h\bmod h$ by $(b/h)d_h\equiv p\bmod h$. This identifies the tuple only because there is one representative per prime and residue. The powers $b\asymp X^{0.805}$ and $D/b=O(X^{0.161})$ give $b<p$ and $(p-D)/b\asymp X^{0.195}$ eventually. The integer count $b$ therefore identifies a direction also modulo $p$, and the construction has enough padding.
* **Torsion.** The maps $A,B$ of [Section 2](../projections/README.md#2-a-five-projection-inequality) require only invertibility of 2 and 3 to recover $\nu$. Recovering $d$ from $x$ and $x+2d$ requires only invertibility of 2. No ordering of residues or torsion-free hypothesis enters. The same projection proof holds modulo any integer coprime to 6 for a set with injective directions. Count zero once in the ambient set before using the projection bound, then delete it.
* **Marker budget.** Under the [order-two input](../review.md#63-finite-schedule-and-strict-margins), attaching a marker of prime count between $2^{0.00001L}$ and twice that incurs $0.00001L+O(1)$ bits of log count and log reciprocal-mass loss after the averaging step. This fits the count cap $2.72182L$ and leaves log mass above $0.29818L$ from the initial $2.7218,0.2982$ budgets. Further, $5.742-2(2.72182)-0.29818=0.00018$ and $0.29818-5.742(0.05192)=0.00005536$. These margins only check the transfer of budgets. The supply of normalized records, their separation, and the uniform analytic prime estimate in the earlier construction remain dependencies.
* **Alternative short witnesses.** Each transformed invariant is $N_j=N_0+2jb^2$, independent of the final padding. It remains coprime to $b$ because $N_j\equiv-D^2\bmod b$. Comparing with a smaller count $b'$ yields a nonzero determinant $b'N_j-bN'$ since $N_j/b$ has reduced denominator $b$. Discard the whole tuple if any variant hits a residue realizable at a prohibited smaller count. This costs at most six times the previous determinant bound and keeps all five projections intact for every retained tuple.

## 4. If a separate lower bound on prime hits becomes available

Under the same five-pool assumptions, there is a weaker second-moment target when one has separate control of the first moment on primes. Write $F(n)$ for the hit count, $M\asymp X^\gamma$ for its average scale, and suppose on $X<n\le2X$ that
$$
 \sum_{p\ {\rm prime}} F(p)\gg XM/\log X,\qquad
 \sum_n F(n)^2\ll X^{1+\delta}M^2,\qquad 0\le\delta<4\gamma/3.
$$
Hölder on primes, with $F=(F^{4/7})^{7/10}(F^2)^{3/10}$, gives
$$
 \sum_p F(p)^{4/7}\ge
 \frac{(\sum_p F(p))^{10/7}}{(\sum_n F(n)^2)^{3/7}}.
$$
Thus the reciprocal mass of distinct nonzero offsets from these witnesses is $\gg X^{(4\gamma-3\delta)/7}/(\log X)^{10/7}$, after subtracting at most one per prime before weighting. If the optional short-witness deletion is imposed under the tilted bound, its cost is $o(XM/\log X)$ in the first moment and can only lower the second moment, so the conclusion persists. Neither moment estimate is established here. A first moment alone still permits concentration on too few prime rows.
