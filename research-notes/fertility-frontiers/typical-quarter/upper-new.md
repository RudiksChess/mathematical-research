# A power saving unless many disjoint large spare subtrees are present

**Rudik Rompich · proof draft for review**

Use the prime offset sets $S_p$ and $U(y)$ of [the transfer](transfer.md). Attach the fresh final maximum to the eligible prefix, obtaining a word $V$ with $H(V)=p$. In its canonical hare tree retain only **spare** vertices, of types $(1,1),(2,1),(2,2)$ as in [the local table](inventory.md#1-which-data-matter). Call a retained vertex large if its own hare count exceeds $B=1024$. Let $l(V)$ be the largest number of pairwise disjoint large spare subtrees. For $c>0$ let $S_p(c)$ be the offsets admitting at least one witness with $l(V)\le c\log p$.

**Proposed theorem.** There are absolute $c,\delta>0$ for which
$$
 \sum_{p\le y}\frac{|S_p(c)|}{p}=O(y^{1-\delta}).
$$
This allows arbitrary depth, arbitrary multiplicities of the small side factors, and both single and doubled terminal maxima. For instance even the family in which **all** large spare vertices lie on one path falls under the power saving. Neither $c$ nor $\delta$ is optimized. The proof uses no prime-distribution estimate.

Consequently, if $U(y)=y^{1-o(1)}$, almost the entire weight must come from offsets for which **every** witness has more than $c\log p$ disjoint large spare subtrees. The conclusion concerns widths in trees of local offset witnesses. The [branching argument](branching.md) further allows any number of large leaves at bounded branching depth. The unrestricted power saving remains open.

## 1. Encoding a spare vertex

Write $z=(1-u)^{-1}$, $C=1-u+u^2$, $K=zC=1+u^2z$ and $L(P)=z(P-P(0))/u$. Use $G$ for the hare cut series. At a spare vertex let $G_i$ be its $d$ nearest spare descendant series. The [full vertex formulas](../round8/upper.md#1-local-computations) give a compressed input
$$
 P=z^n C^j\prod_{i=1}^d G_i,\qquad
 n=0\text{ or }n\ge2,\qquad 0\le2j\le d+\lfloor n/2\rfloor.
$$
Indeed a suppressed constant leaf contributes $z^2$ or $z^3$, so there are at most $\lfloor n/2\rfloor$ such leaves. A suppressed ternary full vertex contributes $C$, a binary full vertex contributes no multiplier. Count a further $C$ for type $(2,2)$. Collapsing the forest below the vertex to one original child consumes two leaves per ternary join and one per binary join, leaving one leaf. In type $(2,2)$ the forest has two original children, yielding the stated weak inequality after counting the extra $C$. In the other two types the inequality is strict. Always $d+\lfloor n/2\rfloor\ge1$.

The output series is $L(P)$ in types $(1,1),(2,2)$, and $L(C L(P))$ in type $(2,1)$. Child order can be forgotten. Set $h_i=G_i(0)$ and $D_i=[u]G_i$. The count of the first lift divided by $\prod h_i$ is
$$
 m=n-j+\sum_i D_i/h_i,\qquad D_i/h_i\ge 2 .
$$
Here $m\ge2$ and $m\gg 1+n+d$ by the displayed bound on $j$, checking $d=0,n=2$ separately. A second lift gives count $[u^2]P\ge [u]P$ for genuine inputs of type $(2,1)$ by appending an empty slot. In fact the coded inputs with strict inequality can all be realized for hare by taking the maximum number of suppressed leaves, using the prescribed number of ternary joins and filling in binary joins, on disjoint descending alphabets. The equality case uses type $(2,2)$ with one less ternary join. The rule also works if a genuine $(2,2)$ is encoded by an allowed $(1,1)$ yielding its very same output. This encoding only needs agreement of hare series.

## 2. A correction for ternary joins

In the tortoise tree of $V$ let $b(W)$ be the ascent-minus-descent balance of a hare node minus the number of complete tortoise lifts contained in it. This is zero at the root, and is bounded by the sum of child values plus the balance increment. Suppressed constant leaves have $b\le0$. A binary full vertex adds zero and a ternary full vertex subtracts one. The [interval lemma](../round8/upper.md#2-comparing-the-two-trees) and its [loss case](../round9/inverse.md#1-four-levels-of-the-two-trees) imply that spare vertices have $b\le1$, and $b\le0$ at doubled spare vertices. Thus each compressed spare vertex satisfies
$$
 b\le 1-j+\sum b_i .
$$
This includes type $(2,2)$ whose actual balance increment is zero and whose $j$ includes the additional $C$.

For a small code, compute $a$ recursively as the minimum of $1-j+\sum a_i$ and the cap $1$ for a first lift with strict inequality, $0$ otherwise. Then $a\ge b$ for every representative encoded. We may omit the second-lift code at $d=0,n=2,j=0$ since $L(C L(z^2))=L(z^3)$ and the latter has a larger cap. Indeed $C L(z^2)=z^3+1$. This replacement is confined to small subtrees. The [catalogue](upper_new.py) enumerates all other small codes, counting distinct codes even if their jets agree.

For $p>B$ the large spare vertices form a rooted tree with $l(V)$ leaves by monotonicity. At each large vertex designate its nonlarge compressed children as **sides**, recorded by small codes. Give the vertex weight
$$
 \omega=\lambda^{j-1-\sum_{\rm sides}a_i},\qquad \lambda=3/4.
$$
The product of these weights over all large vertices is at least one. This follows by summing the preceding $b$ inequalities, cancelling all nonroot large vertices and using $b(V)=0$. This permits summing over independent decorations even though a particular decoration can have weight below one.

## 3. A uniform estimate along a path

Consider a large vertex with exactly one large child. Its letter records its mode (one or two lifts), $n,j$ and a multiset of $s$ sides from the finite catalogue. Here $d=s+1$. A path reads letters upwards and acts on $F=G/z$ by one or two updates $F\mapsto (AF-F(0)A(0))/u$. The first multiplier is $A=z^{n+1}C^j\prod_{\rm sides}G_i$. The second, if present, is $K$. They preserve coefficientwise comparisons.

A nonempty word has $G=z^2\sum_{i\ge0}c_i(uz)^i$, where $c_i$ counts weighted cuts into $i+1$ **nonempty** factors, by inserting empty slots. Thus $c_0=h$ and $c_1=D-2h$. Use the smaller positive first multiplier
$$
 A_*=z^{n+1+2s-j}\prod_{\rm sides}\big(h_i+(D_i-2h_i)u\big).
$$
This drops $K^j$ and weakens each $uz$ to $u$. The power of $z$ is at least one. Keep $K$ as the second multiplier.

For each elementary update with multiplier $A_*$ or $K$ use evaluation cost $w(u)=A_*(u)/u$ or $K(u)/u$. For a whole letter let $w_{\rm let}(u)$ be the product of its one or two costs. We will use
$$
 \sup_{0<u\le 1/2}\sum_{\rm letters}\omega\,w_{\rm let}(u)^{-\sigma}<1 \tag{1}
$$
at some $\sigma<2$, $\sigma>1$. Section 4 verifies it. We detail why this controls paths, since a path does not have to use the same evaluation point throughout.

For a string of $r$ letters with $n+s\le M$ write $R$ for the ratio of final to initial count, taking the infimum over genuine starting series. The [block argument of Round 14, Sections 2–3](../round14/pressure.md#2-a-lower-estimate-for-the-cost-of-a-block) gives
$$
 \sum_{\text{such strings}}R^{-\sigma}\prod\omega
 \le \exp\big(O_B(r^{2/3}\log(M+4))\big). \tag{2}
$$
Here are the necessary details of the extension. Use one degree draw per elementary factor of each update. The factors are powers of $z$ split into single copies, $K$, or linear polynomials $h+cu$ from the fixed catalogue. Each draw is tilted proportionally to its coefficient times $u$ to its degree. Its mean is at most one for $u\le1/2$, its variance is $O_B(1)$ times its mean, and the negative log probability of zero is $O_B(1)$ times its mean. The last assertion for a linear factor follows by comparing $\log(1+cu/h)$ with $cu/(h+cu)$ over a fixed bounded interval. Each update has total mean at least one at $1/2$ and at most one at $1/(C_B(M+4))$ for a large constant $C_B$.

If there are $r'\in[r,2r]$ updates, minimize the log product of their costs over decreasing log parameters $t_i=\log u_i$. A minimum lies in the preceding interval by clipping. At a minimum in the unrestricted range $t_i<0$ each maximal constant block has zero sum of mean minus one, and every partial sum is nonnegative, by perturbing a block or raising a prefix. In particular the weighted sum of mean minus one times $t_i$ also vanishes. Such a minimum exists by the same clipping, since each cost is nondecreasing above $1/2$.

Force a shortest suffix of elementary factors with total mean $\ge3(r')^{2/3}$ to draw zero, overshooting by at most one. The remaining draws have maximal centered partial sum in absolute value $\le(r')^{2/3}$ with probability $1-O_B((r')^{-1/3})$ by the independent maximal inequality. Consequently with probability $\exp(-O_B((r')^{2/3}))$ or greater all centered partial sums are bounded by $4(r')^{2/3}+1$ and total degree falls short of $r'$ by at least $2(r')^{2/3}$. Choose the initial degree to be that shortfall. Starting $F$ has every coefficient at least its count. The partial degree excess over the update number plus the initial degree stays nonnegative until the forced suffix, and thereafter decreases to zero. This is exactly the survival condition for the coefficient shifts. Summation by parts against the monotone $t_i$ bounds the log loss in passing from probabilities to coefficient weights by $O_B((r')^{2/3}\log(M+4))$. For bounded lengths enlarge the constant using $R\ge\prod_{\rm sides}h_i$ and the finite catalogue (or force all draws to be zero at cost $O_B(r')$ since total mean is $r'$).

Round the log parameters down on a mesh $r^{-1/3}$, keeping a common grid for all letters. This can raise each log cost by at most $r^{-1/3}$. At most $O_B(r^{1/3}\log(M+4))$ letters straddle two different grid points. At these letters use the **larger** of the two $u$ values for both updates. Only the second cost changes and its log changes by at most the log gap since its derivative with respect to log $u$ is between $-1$ and zero. The sum of such gaps is $O_B(\log(M+4))$. The possible monotone grid lists for the $r$ letters number at most $(r+1)^{O_B(r^{1/3}\log(M+4))}$. For each list drop the requirement that a given string produced it, and apply (1) independently per letter. This proves (2).

Remove the cutoff as in [Round 14, Section 4](../round14/pressure.md#4-removing-the-cutoff) with complexity $k=1+s+\log(n+2)$. For strings with $R\le e^N$ the sum of complexities is $O(N)$ since $m\gg 1+n+d$, $m\ge2$, and each side costs a factor at least two. Take intervals $(T,T^5]$ starting at $T=\log N$, iterating $T\gets T^5$ while $T^5\le N$. There are $J\to\infty$ intervals, so one has total complexity $O(N/J)$ in it.

Delete the letters of that medium range. Deleting lowers the count, since $A_*$ contains a factor $z$ and has other factors nonnegative with constant at least one. Even for a double update the first shifted output dominates the incoming series and is nondecreasing in degree, so the second update also dominates the incoming series. This comparison applies to the true multipliers using $G_i/z^2$ nonnegative. At cost $\exp(O_B(N/J))$ one may restore all their data and weights. Indeed there are $\exp(O_B(k))$ letters in each integer complexity bin and $\omega\le\lambda^{-1-s}$. Summing over bin lists costs at most the number of compositions of $O(N/J)$.

Letters above $T^5$ number $h=O(N/T^5)$. Their individual weighted inverse costs have bounded sum by $m\gg1+n$, the geometric sum over $j$ and the finite multiset product $\prod_i(1-\lambda^{-a_i} h_i^{-\sigma})^{-1}$, finite for $\sigma$ sufficiently close to two. All remaining runs have $n+s\le 2e^T$. Use (2) on them. The total log cost is $O_B(T N^{2/3}(h+1)^{1/3})=o(N)$. All starting series in this argument may equivalently be allowed to have $[u^i]F\ge F(0)>0$ at all $i$, a property preserved by each whole letter. This ensures the same infimum bound after deletion. Choices of length, interval and marked positions cost $\exp(o(N))$ since $O(N/\log N)$ positions are marked. We get total weighted inverse $\sigma$-power through $e^N$ of $\exp(o(N))$ or less. Summation over integer bins in $\log R$ therefore gives a finite total for every $\sigma<\sigma'<2$.

## 4. The pressure certificate

We overcount by including both modes for every allowed letter, using $(u/K)^\sigma\le u^\sigma$ for the second update. At $\sigma=2$ put $q=(1-u)^2$, and set
$$
 x_i=\frac{\lambda^{-a_i}}{(h_i+(D_i-2h_i)u)^2},\qquad
 m_s=[t^s]\prod_i(1-x_i t)^{-1}.
$$
Here $i$ ranges over small codes, not over positions. With $J=\lfloor(s+1)/2\rfloor$ the following bounds the left-hand summand in (1) after summation over all letters at $u$:
$$
 \frac{u(1+u^2)}{\lambda(2-u)}
 \sum_{s\ge0} m_s\left[
 (1-q+q^2)\sum_{j=0}^{J}\lambda^j q^{1+2s-j}
 +\frac{\lambda^{J+1}q^{3J+2}}{1-\lambda q^3}\right]. \tag{3}
$$
Indeed $j\le J$ permits $n=0$ or $n\ge2$. Larger $j$ requires $n\ge4j-2(s+1)$. Summing $q^n$ and then the remaining geometric tail gives (3). The second multiplier is treated in the prefactor. In a neighborhood of $\sigma=2$ use instead $q=(1-u)^\sigma$, $x_i$ with denominator to power $\sigma$, and prefactor $u^\sigma(1+u^\sigma)/(\lambda(1-q))$. The prefactor extends jointly continuously by zero at $u=0$. The catalogue is finite with each activity strictly below one, uniformly in a neighborhood. The multiset series converges there uniformly by comparison at $t>1$ sufficiently near one. Thus a strict margin uniformly in (3) proves (1) at some $\sigma<2$.

[The integer check](upper_new.py) uses the following bounds. It retains all 703,981 codes separately, and rounds down $(D_i-2h_i)/h_i$ to a multiple of $1/8$. For each bin it sums $\lambda^{-a_i}/h_i^2$ with upward rounding to a mesh of $10^{-15}$. Divide each bin weight by $(1+ku/8)^2$ for its index $k$, again rounding upwards. This bounds $p_1=\sum x_i$ by less than four even at zero. Only one code has count two, with $x_i\le1/3$. All others have $x_i\le4/27$. For $r\ge2$ use
$$
 p_r=\sum x_i^r\le3^{-r}+(4/27)^{r-1}p_1,\qquad
 s m_s=\sum_{r=1}^s p_r m_{s-r}.
$$
The tail from $s\ge50$ costs less than $10^{-6}$. Indeed $\sum m_s 2^s=\exp(\sum p_r2^r/r)\le\exp(4p_1)<3^{16}$, by $p_r\le3^{1-r}p_1$ and $1/r\le1/2$ for $r\ge2$. The bracket is at most eight and the prefactor is at most one. Use 129 intervals covering $[0,1/2]$. On each, take the prefactor at the right end, bound $1-q+q^2$ by one and take $q$ and the activities at the left end. All remaining arithmetic uses integers, with upper rounding in nonnegative expressions. The [reported bound](upper_new.txt) is at most $0.909$.

For the catalogue itself, a count $h\le B$ needs only $2+2\lfloor\log_2(B/h)\rfloor$ coefficients, since each ancestor consumes at most two orders and doubles the count. Enumerate multisets by designating a greatest child and taking all other children in increasing order with repetitions allowed. One can stop adding children once the product exceeds $B/2$. For a partial product of $d$ children of count $h$ and derivative $D$, the first lift has count at least $D-\lfloor d/2\rfloor h$, since $n-j\ge-\lfloor d/2\rfloor$. This lower bound increases on adjoining children since each adds at least two to $D/h$. At fixed $j$ the least allowable $n$ is bounded below by $\max(0,4j-2d)$, giving the finite loop limits in the code. The minimum becomes increasing after $j\ge\lfloor d/2\rfloor$. If $j>B$, then $d\le\log_2 B$ and even $n-j$ would exceed $B$. The computation uses ordinary integer convolution and shifts throughout. The rule skipping the second lift at $n=2,d=0$ was justified in Section 2.

## 5. Counting trees

Fix $\sigma'$ as in Section 3. Contract the maximal unary runs of the tree of large vertices, allowing an initial run above the remaining root. The remaining rooted tree has $l=l(V)$ leaves and at most $l-1$ branching vertices. At each remaining vertex, for a fixed number $r=0$ or $r\ge2$ of large children, divide the parent count by the product of their counts. The resulting ratio is at least $c_0(1+n)\prod_{\rm sides}h_i$ for an absolute $c_0>0$ by Section 1. Its inverse $\sigma'$-power times $\omega$, summed over local data, is bounded uniformly in $r$ by
$$
 2 c_0^{-\sigma'}\sum_{n\ge0}(1+n)^{-\sigma'}
 \sum_{j\ge0}\lambda^{j-1}
 \prod_i(1-\lambda^{-a_i}h_i^{-\sigma'})^{-1}<\infty .
$$
Here we keep the large children ordered and the sides unordered. No interleaving is needed since all child series multiply commutatively. Each unary run has bounded total weighted cost by Section 3. There are at most exponentially many ordered tree shapes in $l$ by the usual parenthesis encoding. The count ratios telescope, and the weight of any actual complete code is at least one by Section 2. Each code determines the root series and hence the offset. Thus for some constant $A>1$ the sum of $p^{-\sigma'}$ over distinct prime-offset pairs admitting such witnesses with $l$ leaves is at most $A^l$.

On $(y/2,y]$ the contribution to the inventory sum with $l\le c\log p$ is therefore $O(y^{\sigma'-1+c\log A})$. Choose $c>0$ with $c\log A<2-\sigma'$ and sum dyadically, absorbing the finitely many primes below $B$. This proves the stated obstruction.

The remaining case allows linearly many nontrivial large branchings in the logarithm of the prime. Extending the finite catalogue to every size in the pressure computation would require a new uniform bound. No such bound follows from this certificate.
