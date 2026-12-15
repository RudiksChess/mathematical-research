# Transfer of common-input moments for arbitrary sparse profiles

This proposed extension uses the [single-map comparison](../transfer.md), the [agreement insertion rule](../agreement.md) and two [template arguments](threshold.md). The hypothesis here is only $K=o(N)$. Order matters, as large multiplicities at the top can consume a macroscopic fraction of the word before free gaps proliferate.

## Statement and computable test

Write the prescribed profile in **decreasing label order**, so $k_i$ counts copies of the $i$th largest letter. Let $K=\max_i k_i$ and $N=\sum_i k_i$. Write $A(V)=|V|!/\prod_{i\in V}k_i!$ for the multinomial count of any segment of classes, using $|V|$ for the number of occurrences. Write $C(w)$ for the common-input count and $S_q$ for its unnormalized positive moment sum as in threshold.md, including support at zero.

Set $f_0=1$. For successive classes define
$$
 g_i=\min(f_{i-1},k_i),\qquad f_i=f_{i-1}+g_i,
 \qquad b_i=\binom{f_{i-1}}{g_i}\binom{k_i-1}{g_i-1}.
$$
Stop at the first index $m$ with $f_m\ge K$, or at exhaustion if earlier. At $K=1$ stop immediately. Let $U$ be the first $m$ classes, $V$ the rest, $R=|V|$, and $B=\prod_{i=1}^m b_i$.

**Claim.** Whenever $K=o(N)$, for each fixed $q\ge0$,
$$
 \log S_q=\log B+\log A(V)+R\log L_q+o(N).
$$
At $q=1$ the error is $O(K\log(eN/K))$. Equivalently the moment of order $q$ differs from the count of agreements by the factor $L_q^R\exp(o(N))$. The agreement probability thus has an explicit profile-dependent exponential-scale estimate $B A(V)/A(U\cup V)$. For a uniform profile, $f_i=2^i$ until the stopping index, $B=\exp(O(K))$, and this reduces to the uniform threshold.

## Upper prefix

Each prefix word produced by taking $g_i$ gaps at every step has exactly $f_m<2K$ free gaps, and $B$ words arise this way. All other agreeing words have no more free gaps. The total count of agreeing prefix words lies in $[B,4^{2K}B]$. Indeed all extensions at step $i$ number at most $\binom{f_{i-1}+k_i-1}{k_i}$, counting weak allocations. Dividing this by $b_i$ costs at most $4^{g_i}$. If $f\ge k$, the ratio $\binom{f+k-1}k/\binom fk$ decreases in $f$, so it is bounded by $\binom{2k-1}k$. If $f\le k$, the ratio $\binom{f+k-1}{f-1}/\binom{k-1}{f-1}$ decreases in $k$, giving the analogous bound. Sum $g_i=f_m-1$.

An agreeing upper word is a plane binary tree with an entire maximal run of multiplicity $r$ recorded at each node. The node input has form $A z D z^{r-1}$ and output $S(A)S(D)z^r$. The free gaps are its external slots. Hence the number of nodes is $f-1$ if it has $f$ free gaps. **A fixed upper output comes from at most $\exp(O(K\log(eN/K)))$ upper words.** The shape of at most $2K$ nodes and a composition of $N-R$ into their positive multiplicities suffice, by reading the output in postorder and reconstructing the input in inorder with the specified terminal runs. This uses $4^j$ shapes and at most $\binom{N}j$ compositions for $j$ nodes, including a convention for the empty prefix. Write $E=K\log(eN/K)=o(N)$.

## Combining templates

For each agreeing upper input prescribe the lengths of all its free gaps, summing to $R$. There are $e^{O(E)}$ length vectors per word by stars and bars. Upper input and vector together form a template. Its contribution to the count of an output is exactly the product of the common counts in the lower slots, since the prescribed output intervals are known. For the $q$th moment summed over targets, denote its contribution taken alone by $B_q(\mathbf l)$, which depends only on the vector $\mathbf l$ in slot order. As in the uniform argument,
$$
 B_q(\mathbf l)=\sum_{y\in A_V}\phi_q\left(\prod_i C(y_i)\right)
$$
where $A_V$ denotes the arrangements of $V$ and $y_i$ are the prescribed segments.

There are at most $Be^{O(E)}$ templates. Crucially **each target sees only $e^{O(E)}$ templates**, since deleting every lower symbol determines the upper output. Thus summing moments separately over templates incurs only a factor $e^{O_q(E)}$, by the usual power-mean inequality, including support. For any one prescribed vector $\mathbf l^*$ of length $f_m$ available on all maximal-gap prefix words, we obtain
$$
 Be^{-O_q(E)}B_q(\mathbf l^*)\le S_q\le Be^{O_q(E)}\max_{\mathbf l} B_q(\mathbf l).
$$
At $q=1$, the upper bound uses $B_1\le A(V)$. For a lower bound directly after the prefix, insert the remaining classes into distinct gaps at each step. After $L$ lower letters have been placed, $f_m+L\ge K+L$ gaps are free, giving at least $\binom{L+k_i}{k_i}$ choices. These telescope to $A(V)$. If there are no lower classes, this factor is one.

## Suffix moments

When $R=O(K)$ the $q=1$ argument and $1\le\prod C(y_i)\le4^R$ on positive terms give the claim for all $q$. Indeed each positive product to power $q$ differs from itself by at most $4^{R|q-1|}$ in either direction. Otherwise it suffices by subsequences to take $R/K\to\infty$.

For the upper bound, put $a=f-1\le2K$ fresh distinct separators over a template with $f$ slots. As in threshold.md, fix a shape carrying at least $a!/4^a$ separator orders and graft the inputs between separators. The resulting hare outputs distinguish all retained separator orders and tuples of lower outputs. The single-map comparison applies since $K=o(R)$. Hence
$$
 \max_{\mathbf l} B_q(\mathbf l)
 \le A(V)4^a\binom{R+a}{a} L_q^{R+a} e^{o(R)}
 =A(V)L_q^R e^{o(R)}
$$
using the maximizing template for $a$.

For the lower bound choose a maximal prefix with $f_m\ge K$ and fix a block length $b\ge1$. Take whole largest classes from $V$ until their size $p$ reaches $R/(b+1)$, with overshoot at most $K$. Call these classes $M$ and the rest $W$. Use $K$ of the upper slots as boxes. Distribute middle symbols among boxes so each box is internally repeat-free. As in overlap.md, the number of ordered lists of such words is at least $A(M)e^{-p}$. To see this, each middle multiplicity $u$ offers $\binom Ku$ choices of boxes, and ordering internally gives at least $p!/K^p$ lists per assignment. Use $(K)_u\ge (K/e)^u$.

Fixing a tuple of box shapes costs at most $4^p\binom{p+K-1}{K-1}=4^p e^{o(R)}$ by counting box lengths as weak compositions. The $p+K$ external slots of those shapes accommodate $j=\lfloor(R-p)/b\rfloor\le p$ slots of length $b$ and at most one shorter slot. Fix those slot lengths and keep unused upper slots empty. This prescribes a single vector $\mathbf l^*$ independent of the prefix word. The box outputs recover the middle words and lower outputs in their fixed positions. Average over arrangements of $W$ in the prescribed external slots. The expected number of full slots with any repeated symbol is at most $j\binom b2(K-1)/(R-p-1)=O_b(K)$. Conditional on slot multisets the arrangements are independent. Repeat-free full slots contribute permutation moment $P_q(b)$ and exceptional nonempty slots at least $1/b!$. Markov's inequality as in threshold.md gives
$$
 B_q(\mathbf l^*)\ge A(M)A(W)(4e)^{-p}P_q(b)^j e^{-o(R)}.
$$
Since $A(V)=\binom Rp A(M)A(W)$, the lower rate relative to $A(V)$ is at least $(\log P_q(b)-\log4-1)/(b+1)-h_{\rm bin}(1/(b+1))$ on the log scale per suffix position. Send $b\to\infty$ to conclude.

## Same multiplicities in opposite orders

Take $k=2^n$, with $n$ classes of size $k$ and $k-1$ singleton classes, so $N=nk+k-1$. The size of the whole input space is unchanged on reversing the order of the alphabet. Also $K/N\to0$ in both orders.

* With singleton classes largest, their prefix reaches $f_m=k$ and has $B=(k-1)!$ choices. The suffix has $R=nk$. Dividing the formula by the total number of input words costs just $\binom N{k-1}=\exp(o(N))$ in addition to the suffix normalization. The normalized $N$th root tends to $L_q$.
* With multiplicity-$k$ classes largest, their prefix doubles the free count $n$ times to $k$. Here $B=\prod_{j=0}^{n-1}\binom{k-1}{2^j-1}\le 2^{n(k-1)}$, and only the singleton classes remain. The factors $(k-1)!$ for the singleton orders cancel against those in the full normalization. The multinomial count of the heavy classes is at least $n^{nk}/(nk+1)^n$, since the balanced count is maximal. The normalized $N$th root therefore tends to zero.

Thus reversing the order can move the normalized common-input moments from the full permutation rate to zero, even for identical multiplicities. Each separate map still has the permutation rate in both orders.

## A simpler entropy criterion

Call a step heavy if $k_i>f_{i-1}$ and let $D$ be the set of heavy classes. All such steps lie in the prefix. Let $J$ be the other prefix classes, of total size $j\le2K$, since each contributes its entire multiplicity to the free count. Put
$$
 \alpha=|D|/N,\qquad H_* = \sum_{i\in D}\frac{k_i}N\log\frac{N}{k_i}.
$$
Here $|D|$ counts occurrences. Then whenever $K=o(N)$,
$$
 \boxed{\displaystyle
 \left(\frac{S_q}{A(U\cup V)}\right)^{1/N}=L_q\exp(-H_*)+o(1).}
$$
The error is additive. When $H_*$ is bounded one has the corresponding logarithmic estimate with error $o(1)$.

Indeed $\prod_{i\in D} b_i=e^{O(K)}$. At a heavy step with $f=f_{i-1}$, $b_i=\binom{k_i-1}{f-1}\le(eK/f)^f$. Successive such $f$ at least double, so summing $f\log(eK/f)$ over these steps costs $O(K)$ by a geometric series. For the light steps,
$$
 e^{-O(K)}A(J)\le \prod_{i\in J} b_i\le e^{O(K)} A(J).
$$
For the upper bound use $\binom f{k_i}\le(2K)^{k_i}/k_i!$ and $(2K)^j/j!\le e^{2K}$. For the lower bound let $v$ be the total of earlier light classes. Since $f\ge\max(v,k_i)$, one gets $\binom f{k_i}\ge(f/k_i)^{k_i}\ge(2e)^{-k_i}\binom{v+k_i}{k_i}$. The latter binomials telescope.

Merging $J$ with $V$ costs at most $\binom{N}j=\exp(o(N))$ arrangements. Therefore
$$
 \frac1N\log\frac{S_q}{A(U\cup V)}
 = (1-\alpha)\log L_q-H_*+(1-\alpha)\log(1-\alpha)+o(1).
$$
To obtain this equality, apply Stirling's formula to $N!/[(N-|D|)!\prod_{i\in D} k_i!]$, with $0\log 0=0$. There are $O(\log(K+1))$ heavy classes by doubling, so the total error divided by $N$ vanishes. Finally $H_*\ge\alpha\log(N/K)$, hence $\alpha\to0$ along every subsequence where $H_*$ is bounded. On subsequences where $H_*\to\infty$ both sides of the boxed additive formula tend to zero. This proves the criterion by subsequences.
