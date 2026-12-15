# The common-input statistic has the same exponential rates

**Extension of the moment theorem.** Use the notation of [theorem.md](theorem.md). Assume $K\log^2(N+1)=o(N)$ and use [transfer.md](transfer.md) for the single-map upper bound. Define
$$
 C(w)=|\{x\in X:\mathsf H(x)=\mathsf T(x)=w\}|.
$$
Write $H(w)$ and $T(w)$ for the ordinary single-map counts. For any $a,b,c\ge0$, fix $q=a+b+c$. Then
$$
 \left(\frac1{|X|}\sum_{w\in X}
 \phi_a(H(w))\phi_b(T(w))\phi_c(C(w))\right)^{1/N}
 \longrightarrow L_q.
$$
Here $\phi_0$ is the positive-support indicator. One may also omit any factors with exponent zero provided at least one factor remains. The upper bound follows by dominating the product by $\phi_q(H(w))+\phi_q(T(w))$. For the lower bound it suffices to use $\phi_q(C(w))$, which is no larger than the product.

In particular, the probability that both maps give exactly the same output on one random input has $N$th root tending to $L_1=1$. This does **not** say the probability tends to one. For fixed $k\ge2$ it actually tends to zero, because agreement requires the last $k-1$ input positions to be maxima. This necessary event has probability
$$
 \frac{k!}{N(N-1)\cdots(N-k+2)}.
$$
Indeed hare ends in all $k$ copies of the maximum and tortoise can do so only when each input gap following the second or any later maximum is empty.

## A simultaneous separator construction

Use an integer block length $d\ge1$ (called $b$ in theorem.md). Set $D=\lceil\log_2 K\rceil$. Build $D$ levels of a full binary tree of leaders. At level $i=0,\ldots,D-1$, take whole largest remaining classes until at least $2^i$ occurrences have been taken at that level. At most $2^i$ classes are taken. Divide these occurrences into exactly $2^i$ nonempty monochromatic groups by splitting classes as needed, and assign a group to each node of that level. Ancestors strictly exceed all descendants. The total leader size satisfies
$$
 s\le 2^D-1+KD=O(K\log(K+1)).
$$
This is $o(N)$, so all steps are possible for large $N$. Take the next largest whole classes until their total size $m$ reaches $N/(d+1)$, so $m<N/(d+1)+K$. These are the middle multiset $U$. The remaining small multiset $V$ has size $l=N-s-m$.

Use $K$ of the $2^D$ leaves as boxes for the middle words $P_i$ and leave the others empty. A node of label $z$ with group size $r$ and child inputs $A,B$ has input $A z B z^{r-1}$. Both rules concatenate the child outputs in order and then emit $z^r$. Consequently box outputs occupy fixed positions once lengths are prescribed, including after insertion of small words. For $K=1$ there is just one box and no leader.

### Number of suitable middle words

For each middle symbol of multiplicity $u$, assign its copies to $u$ distinct boxes among $K$ in $\binom Ku$ ways. Once assignments are fixed, let $m_i$ denote box sizes. There are $\prod_i m_i!\ge m!/K^m$ ways to order the boxes internally by the multinomial theorem. Thus the number of ordered lists is at least
$$
 |A(U)| \prod_{u}\frac{(K)_u}{K^u}\ge |A(U)| e^{-m}.
$$
The product runs over middle symbols with $(K)_u=K(K-1)\cdots(K-u+1)$. The geometric mean of these $u$ descending factors is at least $(K!)^{1/K}\ge K/e$.

Among all these ordered lists retain one tuple of tree shapes. There are at most $(m+1)^K 4^m$ possible tuples, so a largest class has at least
$$
 |A(U)| e^{-m}(m+1)^{-K}4^{-m}
$$
lists. Individual tree shapes also fix all $m_i$. Both maps use identical middle trees because each box is repeat-free.

### Grafting small words and counting targets

There are $m+K$ external slots across the middle trees, allowing one slot for an empty box. Assign $g=\lfloor l/d\rfloor\le m$ slots length $d$, one the remainder and all others length zero. Graft words on $V$ exactly as in theorem.md. Restrict each slot to inputs for which hare and tortoise agree. Since middle letters exceed every small letter and the middle trees have distinct labels internally, their upper structure is unchanged under both rules. The leader rule now yields the same global output under both maps.

For fixed shapes and slot lengths, the common output recovers all slot outputs and the entire list of middle words. Indeed box output lengths are fixed, slots occupy known postorder positions and middle postorders recover middle inorders. For fixed middle words and slot outputs, the choices of slot inputs give distinct full inputs since all input boundaries are fixed. Thus $C$ is at least the product of the slot common-input counts on these targets.

Conditional on slot multisets, the same target averaging as in theorem.md applies. A repeat-free slot of length $d$ contributes $P_q(d)$. Every other nonempty slot contributes at least $1/d!$, since its weakly increasing word maps to itself under both maps. At least half the arrangements of $V$ have only $O_d(K)$ exceptional slots, as before. The upper leaders cost at most $N^s$ in comparing counts, since
$$
 |X|=\binom Nm |A(U)|\binom{N-m}s |A(\text{leaders})||A(V)|
 \le \binom Nm |A(U)|N^s|A(V)|.
$$
Consequently
$$
 \frac{\sum_w\phi_q(C(w))}{|X|}
 \ge \frac{e^{-m}4^{-m}}{2\binom Nm (m+1)^K N^s}\,
 P_q(d)^g\,e^{-O_{d,q}(K)}.
$$
The factor $(m+1)^KN^s$ has logarithm $o(N)$ by the multiplicity hypothesis. Taking normalized logarithms and then $d\to\infty$ gives the claimed lower rate. This is a proposed argument pending independent review.

## A limit to this extension

The hypothesis $K=o(N)$ from the single-map comparison is insufficient
for common inputs. Take $n$ letters with $k=4^n$ copies of each, so
$N=nk$ and $k/N=1/n$. In an agreeing word with $r$ copies of the maximum
$m$, the input must be $A m B m^{r-1}$ with $A,B$ themselves agreeing
and below $m$, by the terminal-maximum rule and length preservation.
Such a word is encoded by an ordered binary tree of height at most $n$
in nodes, with one label and run length at each node. There are at most
$2^n-1$ nodes. Even allowing a blank or any label-run pair at each of the
$2^n-1$ possible positions, the count is at most
$(1+nN)^{2^n}=\exp(o(N))$. The number of all input words is at least
$n^N/(N+1)^n$, since equal multiplicities maximize the multinomial count.
Thus the $N$th root of the agreement probability tends to zero here,
in contrast to its limit one under the stated hypothesis.
