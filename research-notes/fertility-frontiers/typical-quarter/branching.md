# A power saving for arbitrary fan-out at bounded branching depth

**Rudik Rompich · proposed extension of the path estimate**

The [path estimate](upper-new.md) controls trees with few disjoint large spare subtrees. We can remove the restriction on their number if the number of successive branchings on a path is bounded. More generally the same power saving holds unless there are many branchings even after deleting any fixed number of terminal layers. This argument depends on Sections 1–4 of that draft, including the pressure certificate.

## 1. What the census cannot see

Take $V=Yv$ with $v$ a fresh maximum, $H(V)=D(Y)=p$. In the spare tree keep just the vertices with hare count greater than $B=1024$. They form a rooted tree when $p>B$. A branch vertex has at least two surviving children. A unary vertex has one.

If there are two disjoint surviving subtrees then
$$
 p\ \ge\ 4(B+1)^2=4\,202\,500.
$$
Indeed both are in $Y$. Let the two chosen subtrees have counts $h_1,h_2$ and consider their least common ancestor in the original hare tree of $Y$. A spare ancestor gives count at least $2h_1h_2$, by the spare count inequality and monotonicity. Its derivative is at least twice its count. A full binary ancestor gives derivative at least $4h_1h_2$, as both child derivatives are at least twice their counts. At a full ternary ancestor the sum of three logarithmic derivatives minus one is at least five. Derivatives never decrease on the way up to $Y$, by the local identities. This proves the bound.

Consequently **all** witnesses in the [census](distribution.txt) through 131,072 have at most one large path. This is compatible with a good fit of $U(y)$ to a near-linear model on the measured range even if that model eventually fails. The data say nothing directly about the size of the contribution requiring multiple branches.

Here is a short example outside that range. Take
$$
 A=(2,3,4,5,1,6,7,8,9),\quad B'=(2,3,1,4,5,6,7,7,8)
$$
and concatenate $A$ with each letter increased by eight, then $B'$, then $18$ to form $Y$. Append $19$ to obtain $V$. The [direct recursion](branching.py) gives [the following counts](branching.txt).

| Word | $H$ | $D$ | $E$ | $T$ |
|---|---:|---:|---:|---:|
| $A$ | 1,099 | 4,124 | 11,203 | 1,099 |
| $B'$ | 1,133 | 4,069 | 10,621 | 563 |
| $Y$ | 1,245,167 | 9,144,323 | 41,146,034 | 618,737 |
| $V$ | 9,144,323 | 50,290,357 | 195,567,064 | 4,804,453 |

Thus $4\,568\,742\in S_{9\,144\,323}$ has a witness with two large branches. This does not establish that every witness for the residue needs them.

In fact multiply $G_Y$ by $z^s$ for any $s\ge2$ using full binary joins to singleton or doubled leaves on lower disjoint alphabets. Each join preserves positivity for both maps. With $(h,d,e)=(H,D,E)(Y)$ this changes the derivative to $p_s=d+sh$ and the next coefficient to $E_s=e+sd+\binom{s+1}{2}h$. Hence
$$
 2hE_s\equiv 2he-d(d+h)=7\,462\,515\,070\,086\pmod{p_s}.
$$
Every prime value $p_s$ avoiding the divisors of that fixed integer supplies a branched witness. All these examples still have only one branch vertex in the large tree.

## 2. A weighted sum over terminal trees

Contract runs of unary vertices, remembering their ordered labels. Define branching depth as the largest number of branch vertices along a path, including endpoints when applicable. For a fixed integer $r\ge0$, let $b_r(V)$ count branch vertices whose rooted subtree has branching depth **greater** than $r$. In particular $b_0$ counts all branch vertices. These are counts after repeatedly removing terminal layers of branch vertices, with depth always measured in the original large tree.

**Claim.** There is a single $\delta>0$ such that for each fixed $r$ there is $c_r>0$ with
$$
 \sum_{p\le y}\frac{1}{p}
 \#\{a\in S_p:\text{ some witness }V\text{ has } b_r(V)\le c_r\log p\}
 \ll_r y^{1-\delta}. \tag{1}
$$
The sum is over primes. The threshold $c_r$ may deteriorate very rapidly with $r$.

Take $1<\sigma'<2$ for which the weighted sum over unary strings in [Section 3](upper-new.md#3-a-uniform-estimate-along-a-path) is finite. Denote this bound including the empty string by $P$. For a large rooted subtree code $T$ set
$$
 x(T)=H(T)^{-\sigma'}\prod_{v\ {\rm large\ in}\ T}\omega_v ,
$$
using the weights in [Section 2](upper-new.md#2-a-correction-for-ternary-joins). We sum over distinct codes. Only genuine local data are needed. We can use restrictions from actual words and choose the small-code replacements consistently, with the original types retained when needed for determining the large vertices. A large type $(2,2)$ is encoded by the same one-lift mode with the extra $C$ as in that note. Each code determines its series, count, weights and large tree.

There is a uniform gap from one for **individual** activities. If a large vertex has $s$ small sides and any number of large children, its weight is at most $(4/3)^{1+s}$ and its count divided by the product of the large child counts is at least $2^{1+s}$. These follow from $a_i\le1$, $j\ge0$, $h_i\ge2$ and $m\ge2$. Multiplying over the tree gives
$$
 0<x(T)\le q=(4/3)2^{-\sigma'}<1 .
$$
Hence for any family with sum $S=\sum_T x(T)<\infty$ the total activity of all **unordered multisets** of such subtrees, including repetitions, is bounded by
$$
 \prod_T(1-x(T))^{-1}\le\exp(S/(1-q)). \tag{2}
$$
This is the step that permits arbitrarily many branches.

For a vertex with either zero or at least two large children, separate its large child counts and sum its remaining cost over local labels. As in [Section 5](upper-new.md#5-counting-trees), a bound independent of the number and identity of those children is
$$
 C=2 c_0^{-\sigma'}\sum_{n\ge0}(1+n)^{-\sigma'}
       \sum_{j\ge0}\lambda^{j-1}
       \prod_i(1-\lambda^{-a_i}h_i^{-\sigma'})^{-1}<\infty.
$$
Here $i$ runs over the finite small catalogue. The bound is also valid when a fixed multiset specifies the number of large children, so there is no additional sum over arities.

Write $S_r$ for the total activity of codes of branching depth at most $r$. A leading unary string followed by a terminal vertex costs at most $PC$. A leading unary string followed by a branch vertex has an unordered multiset of descendant codes, each of depth at most $r-1$. Multiplication is commutative at the attachment, so no ordering of that multiset needs to be encoded. The count ratios telescope, and (2) gives
$$
 S_0\le PC,\qquad S_r\le PC\big(1+\exp(S_{r-1}/(1-q))\big).
$$
Every fixed $S_r$ is finite. This bound alone proves a power saving at every fixed branching depth.

## 3. Keeping the deeper vertices

When $b=b_r(V)>0$, retain just those $b$ branch vertices. They are closed under taking branch ancestors. Give their rooted tree an order on the retained children by sorting their codes. This costs at most $4^b$ shapes by balanced parentheses. A unary string precedes each retained vertex, including the first. At each such vertex every child subtree not leading to another retained vertex has branching depth at most $r$. Record these subtrees as one unordered multiset, independently of the retained children. There is no interleaving cost since the local series only uses the product. A child leading to a retained vertex is accounted for by that vertex and its preceding unary string. Thus the sum of activities for $b$ is at most
$$
 \big(4PC\exp(S_r/(1-q))\big)^b.
$$
For $b=0$ it is at most $S_r$. Original complete witnesses have weight product at least one by the balance argument. Their codes determine the offset. Consequently these estimates bound the sums of $p^{-\sigma'}$ over distinct pairs after choosing one qualifying witness per pair.

Increase the parenthesized constant to $A_r\ge2$. On $(y/2,y]$ the sum in (1) is at most a constant depending on $r$ times $y^{\sigma'-1+c_r\log A_r}$. Take $c_r=(2-\sigma')/(2\log A_r)$, sum over dyadic intervals and absorb primes at most 1,024. This proves (1) with $\delta=(2-\sigma')/2$.

The remaining question is whether these repeatedly branching codes produce enough **distinct** residues. Even an estimate on their total activity would need to be uniform in the depth to give an unrestricted upper bound. The recursion for $S_r$ gives no such uniform estimate.
