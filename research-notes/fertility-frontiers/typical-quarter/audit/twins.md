# A power saving after deleting all repeated siblings

**Rudik Rompich · proposed theorem, third round**

Take the [weighted code](../upper-new.md) of an eligible witness $V$ at prime $p$. Small means count at most $B=1024$. Code equality below means equality as rooted decorated trees, including the local mode, exponents and unordered children. We use the one-lift replacement for a small doubled code described in that note. We can also sort children and fix replacements once and for all.

Starting at the large root, **delete every group of two or more identical large children**, including their whole subtrees. At each retained child repeat the operation, comparing the original codes before any deletions. There is no comparison between children of different parents. On the remaining rooted tree, let $b_r^*(V)$ count vertices of branching depth greater than $r$ that have at least two remaining children. Depth counts branch vertices on a longest downward path including the vertex itself.

**Claim.** There is a $\delta>0$ such that for every fixed integer $r\ge0$ there is $c_r>0$ with
$$
 \sum_{p\le y}\frac1p
 \#\{a\in S_p:\text{some witness }V\text{ has } b_r^*(V)\le c_r\log p\}
 \ll_r y^{1-\delta}.
$$
The sum is over primes. This extends the [bounded-depth estimate](../branching.md) even to trees with unbounded original branching depth, for example every complete binary construction in which both sides always agree. It is a statement about **distinct offsets**, using the cheapest witness for each. We give a proof conditional on the path estimate and balance inequalities in the earlier draft.

## 1. A convergent sum over trees of all depths

Write $H(T)$ for a code's count. Give a small code weight $W(T)=\lambda^{-a(T)}$ with $\lambda=3/4$ and cap $a(T)$ as in [Section 2](../upper-new.md#2-a-correction-for-ternary-joins). Give a large code weight $W(T)$ equal to the product of the local weights $\omega$ over its large vertices. For either size,
$$
 W(T)\le\lambda^{j-1}\prod_{i=1}^d W(T_i).
$$
Here the $d$ children are **all** nearest spare descendants, including small ones. This is equality for large codes and follows from $a\le1-j+\sum a_i$ for small ones.

We claim
$$
 \sum_T W(T)^2 H(T)^{-7/2}\le 4/5. \tag{1}
$$
Sum over possible codes with each unordered multiset counted once. The root parameters satisfy $n=0$ or $n\ge2$, $d+\lfloor n/2\rfloor>0$, $0\le2j\le d+\lfloor n/2\rfloor$. Its count is at least $m\prod_i H(T_i)$ with $m=2d+n-j\ge2$. The one-lift mode satisfies this by the derivative formula. The two-lift mode only increases the first count. There are at most $M_{dnj}=2$ modes, reduced to one when $2j=d+\lfloor n/2\rfloor$ or $(d,n)=(0,2)$. The latter reduction uses the small replacement. The parameters and children determine the count and hence the size class, so there is no extra choice at $B$.

Induct on height, overcounting the children by ordered lists. At $x=4/5$ the inductive bound is
$$
 \sum_{d,n,j} x^d M_{dnj}\lambda^{2j-2}m^{-7/2}<0.787<x .
$$
The [integer certificate](twins.py) rounds each inverse power upwards by integer square root through $d<40,n<128$. Elsewhere use $C=2\lambda^{-2}/(1-\lambda^2)$ to sum the mode and $j$ factors. For $n\ge128$ use $m\ge3n/4$ and bound the sum by $C(4/3)^3/(2\cdot127^2(1-x))$. For $d\ge40,n<128$ use $m\ge d$ to get at most $128Cx^{40}/(40^3(1-x))$. Monotone passage in height gives (1).

## 2. Cost of deleting repetitions

For $1.999\le\sigma\le2$ write $x_T=W(T)H(T)^{-\sigma}$. Each individual $W(T)\le H(T)^{\log_2(4/3)}$ by induction since each spare costs a factor at least two in count. Thus $x_T<1/1024$ for large codes. The small code $L(z^2)$ contributes $(4/3)^2 2^{-7/2}>0.15$ to (1). Consequently
$$
 \sum_{H(T)>B} x_T^2
 \le (0.8-0.15) B^{7/2-2\sigma}<0.65/31 .
$$
At one vertex, including the empty choice, arbitrary unordered groups with multiplicities at least two have total cost
$$
 D=\prod_{H(T)>B}\left(1+\frac{x_T^2}{1-x_T}\right)
 \le\exp(t),\qquad t=\frac{0.65}{31(1-1/1024)}<0.021. \tag{2}
$$
This includes the true weights of **all** erased vertices, even if their internal branching is unrestricted. No independence of subtrees is assumed. We enlarge the sum by forgetting compatibility.

## 3. The remaining unary strings

Suppose exactly one large child survives, $s$ small side codes remain and $k$ large children were erased. Fix $n$, retain the mode and set
$$
 J=\lfloor(1+s+\lfloor n/2\rfloor)/2\rfloor,\qquad j_0=\min(j,J).
$$
Use the original unary alphabet with $j_0$, allowing both modes even at equality as in the [pressure certificate](../upper-new.md#4-the-pressure-certificate). These relaxed letters are used as positive series operators only. For $F=G/z$, the first multiplier of the actual update equals the reduced one times
$$
 C^{j-j_0}\prod_{\rm erased}G_i,\qquad C=1-u+u^2 .
$$
This extra factor dominates its constant $\prod H_i$ coefficientwise. Indeed $G_i/z^2$ is nonnegative, $zC=1+u^2z$, and $j-j_0\le\lceil k/2\rceil\le2k$. Dropping the constant term and shifting is a positive linear operator. A second update, when present, has the same positive multiplier in both computations. Along the entire string the count ratio therefore dominates the reduced one times the product of all erased counts.

At fixed reduced letter its possible preimages have additional weight $\lambda^{j-j_0}$ apart from erased subtree weights. With no erased children there is no change. Otherwise sum this extra exponent at cost at most $1/(1-\lambda)=4$. Using (2) gives the uniform factor
$$
 F_*=1+4(D-1)\le1+4t/(1-t).
$$
At exponent two the weighted pressure is bounded by $0.909F_*<0.99$ by the [exact arithmetic check](twins.txt). Thus continuity of the **old** upper bound times the same constant allows some fixed $\sigma<2$ above $1.999$ with strict margin. No continuity theorem about an infinite new catalogue is required.

Apply the [unary string proof](../upper-new.md#3-a-uniform-estimate-along-a-path) to the reduced alphabet with each letter weight multiplied by $F_*$. In particular the complexity counts concern reduced letters only, and $F_*^{\#\text{deleted medium letters}}$ costs $\exp(o(N))$ in the cutoff argument there. The relaxed letters have first multiplier divisible by a positive copy of $z$ and other factors with nonnegative coefficients. On starting series $[u^i]F\ge F(0)>0$, the first update thus yields nondecreasing coefficients, and applying the optional second shift with multiplier $zC$ preserves the required lower bound. The first count ratio is at least $(2+2s+n-j_0)\prod_{\rm small}H_i$ since $[u]G/G(0)\ge2$ for the distinguished input. These are the inequalities required even at the relaxed boundary. We obtain finite weighted cost for the decorated strings at any slightly larger $\sigma'<2$, using (2) also at $\sigma'$.

## 4. Restoring the remaining tree

At a vertex of remaining arity zero or at least two, the old bound uniform in arity remains valid times $D$. Indeed keep the erased multiset separately, bound the ratio to the product of **all** large child counts below by $c_0(1+n)\prod_{\rm small}H_i$, and sum over all $j\ge0$. The product of erased weights times inverse count powers is already in (2).

Now apply [the multiset proof](../branching.md#2-a-weighted-sum-over-terminal-trees) to the remaining tree with these new vertex and string bounds. More explicitly, for any remaining-depth bound $r$ let $S_r$ be the sum of full activities at exponent $\sigma'$ over original large codes meeting it. With a fixed finite $C'$ for a leading string and one non-unary vertex, $S_0\le C'$ and $S_{r+1}\le C'(1+\exp(S_r/(1-1/1024)))$. This uses the individual bound for the full activities, including all erased children. For $b=b_r^*>0$ retain the $b$ deep branch vertices, with at most $4^b$ ordered shapes. Each accepts one entering string, an erased multiset already charged, and a multiset of remaining shallow subtrees of total cost at most $\exp(S_r/(1-1/1024))$. The resulting sum is $\le A_r^b$ for a fixed $A_r\ge2$. Each eligible full code has $W\ge1$ by balance and determines its residue. Sum over $b\le c_r\log y$ on a dyadic interval, taking $c_r=(2-\sigma')/(2\log A_r)$ as before. This proves the claim.

The unresolved trees have many successive branches with singleton child codes even after repeated groups are removed. The proof does not bound the total first moment of those trees.
