# Why the unit-fertility correction fails for tortoise

Use $T$ in place of $H$ throughout the definition of $C_j$ and $G_W$ from [the square-root note](SHORT_HARE.md), with $z=(1-t)^{-1}$.

**Claim.** For any finite word, write $v$ for the least $j$ with $C_j(W)>0$. If $C_v(W)=1$ then
$$G_W=t^v z^{|W|+1}.$$
In particular $T(W)=1$ forces $G_W=z^{|W|+1}$, hence $C_2=\binom{|W|+2}{2}$. The free additive adjustment in the hare construction cannot be reproduced by changing a unit-fertility tortoise block of the same length.

**Proof.** Use induction on length. The empty word has series $z$ and a singleton has series $z^2$. If $W=PB$ with $P$ ending in the last occurrence of the maximum and $B$ nonempty, a positive-weight piece cannot contain that last occurrence and any letter after it. Therefore $G_W=t(1-t)G_P G_B$ by counting the boundary immediately after the piece containing that occurrence. Leading coefficients multiply, so the claim follows by induction.

For $W=AmBm$ where $m$ is the maximum and $B$ lies strictly below it (earlier copies of $m$ may occur in $A$), one has
$$G_{AmBm}=G_{Am}T(B)+t(1-t)G_{Am}G_{Bm}=G_{Am}G_B.$$
Indeed, when one piece contains both maxima it is the last nonempty piece and has the form $UmBm$ with $U$ a suffix of $A$. Its tortoise count is $T(Um)T(B)$, also for empty $B$. The last-maximum recursion forces the cut just after the preceding maximum. An earlier cut would put a maximum into the strictly smaller right child, and a later cut would leave the left child ending below its maximum. This argument allows other copies of $m$ in $U$. When the maxima are in distinct pieces, the piece containing the first must end there. This accounts for the second term, using the single-maximum formula $G_{Bm}=z(G_B-T(B))/t$. Again the leading coefficients multiply.

In the remaining case $W=Um$ with $U$ nonempty and $m$ a fresh maximum, the same formula shows that $T(U)>0$ would give $C_0(W)=C_1(U)\ge 2T(U)$ by the endpoint cuts. Thus a unit leading coefficient forces $T(U)=0$. Then $G_W=zG_U/t$, reducing the valuation by one. Substitution proves the stated exponent in every case. $\square$

This concerns only the indicated mechanism. It gives no lower bound excluding other efficient tortoise constructions.
