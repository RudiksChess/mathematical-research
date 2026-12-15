# A necessary growth criterion for unrestricted typical prime rows

This is a proposed proof for review. It allows arbitrary witnesses and arbitrary spare depth. The two main points are to pay for repairing nonpositive subtrees with part of a factorial saving, and to restore coprimality after recording a bounded number of additional Taylor coefficients.

Use $t=\log X$, $l=\log t$, $R(X)=t^2/l$. Let
$$
 W(y)=\sum_{2\le b\le y}\frac{\#\{D_H(V)\bmod b:H(V)=b,\ T(V)>0,\
 |V|\le 2b,\ (D_H(V),b)=1\}}b .
$$
All words have multiplicities at most two. Write
$$
 \beta=\limsup_{y\to\infty}\frac{\log(1+W(y))}{\log y}.
$$
Thus $\beta>0$ means $W(y)\ge y^\delta$ for some fixed $\delta>0$ along an unbounded sequence of cutoffs $y$.

**Theorem.** If $\beta=0$, then for every fixed $c>0$ there is $\epsilon_c>0$ such that
$$
 \#\{X<p\le2X:\ p\ \mathrm{prime},\ \log M(p)\ge cR(p)\}
 \ \ll_c X^{1-\epsilon_c}. \tag{1}
$$
Here $M(p)$ is the largest tortoise count on the double-occurrence row of hare count $p$. The estimate also holds for the log cardinality, by reducing $c$ slightly.

Consequently $\beta>0$ is **equivalent** to some fixed positive coefficient on this scale being attained on $X^{1-o(1)}$ prime rows along a sequence of dyadic intervals. Either statistic suffices. In this case some positive coefficient is actually attained for both statistics on almost all primes along a sequence, by [the sufficient criterion](../round10/residues.md#result). Indeed apply that criterion through $X=\exp(y^{1/C})$ at the good cutoffs $y$, retaining just the upper half $(X/2,X]$. Choose the exception exponent there greater than two and use the prime number theorem.

More quantitatively, the hypothesis of $X^{1-o(1)}$ hits at coefficient $c\in(0,1/4)$ implies $\beta\ge c\exp(-O(1/c))$ with an absolute implied constant. The argument does not prove $\beta>0$. It also does not identify a liminf criterion for every sufficiently large interval.

## 1. Higher coefficients and bounded orders modulo primes

Write $G=G^H=b+Du+Eu^2+\cdots$, $z=(1-u)^{-1}$ and
$$
 o_q(G)=\operatorname{ord}_{u=0}(G\bmod q)
$$
for a prime $q$, allowing infinity. This is the first index whose coefficient is a unit modulo $q$. Orders add under products and multiplying by $z$ leaves them unchanged. A normalized order-$k$ class records the series through $u^k$ up to multiplication by any integral power of $z$, as in [the projection argument](../round11/projection.md).

**Lemma.** If $\beta=0$, then for fixed $k,h\ge1$ and fixed $C\ge2$ the number of such classes on words satisfying
$$
 2\le b\le x,\quad |V|\le C b,\quad T(V)>0,\quad o_q(G)\le h
 \quad\text{for every prime }q
$$
is $O_{k,h,C,\eta}(x^{1+\eta})$ for every $\eta>0$.

*Proof.* Increase the recorded order to $K=\max(k,h+1,3)$, which cannot decrease the number of classes. A power excess over exponent one along any sequence would survive $K-2$ projections, each reducing the recorded order by one and taking any order bound $h'$ to $\max(1,h'-1)$, and leaving order at least two. Here are the details ensuring this works for nonunit inputs.

Retain one representative per class. With $J=1+u^2z$ put $N=2bE-D(D+b)$. Choose $d=0$ unless $N=0$, in which case choose $d=1$. Keep the larger of the two mode groups. A legal step with shift $s\ge2$ and this mode produces
$$
 G'=\frac z u (z^sJ^dG-b),\qquad
 a=H'=D+sb,\qquad 2bD'=a^2+3ba+N+2db^2.
$$
Both modes preserve tortoise positivity by [the word constructions](../round10/polynomials.md#the-family), including for general positive inputs. The child has length less than $2a$ by the spare-root bound. The [successive coefficient estimate](../round9/transfer.md#sufficiency) gives $D/b=O_C(x)$, $E/b=O_C(x^2)$ and the next ratio $[u^3]G/b=O_C(x^3)$.

Take all $a\in(x^6/2,x^6]$ in this progression avoiding primes dividing $N+2db^2$ outside $b$. This integer is nonzero of size $O_C(x^4)$. Inclusion-exclusion as in [the one-step projection](../round11/projection.md#1-one-fewer-coefficient) gives $\gg_C (x^6/b)x^{-o(1)}$ choices. If $q\mid b$ the order decreases by exactly one since the constant disappears modulo $q$. Otherwise $q\mid a,D'$ is impossible by the displayed identity. This gives the claimed order reduction whenever $h\ge2$.

For injectivity, two outputs in the same class have the same $a$ and the same invariant $N'/a^2$. By [the quartic formula](../round11/projection.md#4-a-quartic-test-at-arbitrary-depth),
$$
 N'/a^2 = a^2/(12b^2)-1/12+O_C(x^2).
$$
This is a formal coefficient identity also for signed inputs. In detail, writing $G$ in the local parameter $v$ with $z=e^v$, its derivatives divided by $b$ of orders one through three are $O_C(x),O_C(x^2),O_C(x^3)$. The half-centered second sum with the mode adjustment is $O_C(bx^2)$ and the third centered sum $O_C(bx^3)$, giving the error above. Distinct $b\le x$ are impossible since $1/b^2$ has spacing at least $x^{-3}$. At fixed $b$ the two $D'$ differ by $O_C(x^3)<a$, so congruence modulo $a$ gives exact equality. The aligning shift is therefore zero. Reversing the displayed step gives the padded inputs through one order higher, so the original normalized classes coincide. A fixed representative and $a$ determine $s$. Thus a family of $x^{1+\eta}$ classes yields at least $(x^6)^{1+\eta/6-o(1)}$ classes at the new scale.

After the stated projections all orders are at most one, exactly the unit condition. Since $K\ge3$, we perform at least one such step even if $h=1$, which ensures the length restriction $2b$ at the resulting count. Apply the ordinary [unit projection lemma](../round11/projection.md#1-one-fewer-coefficient) once at order two. At order one a power excess contradicts $\beta=0$ since each class contributes at least the reciprocal of the final cutoff to $W$. This proves the lemma.

## 2. Paying for tortoise defects

For a nonempty hare-positive word $V$, let $e(V)$ be one less than its minimum number of positive tortoise pieces, equivalently the order of $G^T_V$ in $u$. Consider normalized order-$k$ classes represented by words with a spare root, with $o_q(G)\le h$ for all primes and with given defect $e$. Choose one representative for each class at this defect. Write $Z_e(\theta)$ for the sum of $b^{-1-\theta}$ over the classes, where $b=H(V)$.

For every fixed $\theta>0$, if $\beta=0$ then
$$
 Z_e(\theta)\ll_{k,h,\theta} B_e^{1+\theta},\qquad
 B_e=\prod_{j=1}^e p_j,
 \tag{2}
$$
where $p_j$ are the consecutive primes starting at eleven and $B_0=1$.

Indeed use [the repair construction](../round9/transfer.md#sufficiency) with the first $e$ distinct [standard prime words](../round8/construction.md). Prefixing a higher singleton and appending a fresh maximum supplies a unique maximum at cost $z^2$. At each repair one attaches a standard word with the two unique maxima identified and appends a fresh maximum. The hare series multiplies by the standard factor, and the positive tortoise defect drops by one. Thus the repaired word has count $bB_e$, defect zero, and all orders modulo primes at most $h+1$ because each prime divides at most one marker count, and that marker has unit linear residue. Its length is $O(bB_e)$ with an absolute constant. Indeed the input has length below $2b$, each standard word below twice its prime count, and the sum of these primes is at most their product for $e\ge1$. At fixed $e$ the multiplier of the hare series is the same for all inputs and has nonzero constant. Cancelling it over the rationals proves injectivity on normalized classes. The lemma and dyadic summation with $\eta=\theta/2$ give a finite sum of $(bB_e)^{-1-\theta}$ uniformly over the repaired classes, proving (2).

## 3. Stop after a bounded number of large ancestors

Use the [prime reduction and local tree formulas](../round8/upper.md). For a prime counted in (1), take its reduced word $U$ with $T(U)=M(p)$, $A=H(U)<p$, $D_H(U)\in\{p,p+A\}$. Thus $D_H(U)$ is a unit modulo $A$ and $o_q(G_U)\le1$ for all primes. We may take $0<c<1/4$ by decreasing the threshold if needed.

Use the [stopping argument](../round13/growth.md#3-the-exceptional-set-estimate) with $N=2X$, $S=\lceil l^4\rceil$ and length cutoff $L=2(S+1)(2N)^{1/(S+1)}$. Large means length greater than $L$. The number of large hare spares is $O(l^8)$. First stop at every unit or first small spare, with no depth cap. The number of stopped spares is $O(t/l)$ and the number of large tortoise lifts is also $O(t/l)$, by the same argument. Write $C_0$ for an absolute constant in the latter bound. Small lifts together cost $O(t^2/l^4)$ in log fertility.

Fix an integer $d$ with $C_0/(d+1)<c/8$. Modify the stopping rule by stopping also at the first spare with $d$ strict large spare ancestors. Call the stopped spares $V_i$, their number $m$, the number of unstopped spares $a_*$ and the sum of defects $E_*=\sum_i e(V_i)$. All unstopped spares are large, so $a_*=O(l^8)$. We have $m=O(t/l)$ since only $O(l^8)$ large spares were added. Every stopped spare satisfies
$$
 o_q(G_{V_i})\le1+2d \quad\text{for every prime }q.
$$
Indeed the full rows of the local table add orders and any spare row decreases the sum by at most two, including modulo $q$ since a sum cannot have lower order than its summands. In particular any given prime divides at most $1+2a_*$ stopped counts in the entire forest.

A new large stop has length
$$
 |V_i|\le 2(d+1)(2N)^{1/(d+1)}
$$
by the shifted-cut bound on the original tree, since each strict spare ancestor contributes at least one shift. Thus large lifts contained in these new stops cost at most $C_0 (t/l)(t/(d+1)+O_d(1))$ in total log fertility. Small stops cannot contain large lifts. Each large lift costs at most $\log |U|\le t+O(1)$ by the elementary coefficient lower bound $D_H(U)\ge |U|/2$. At least $(c/2)t/l$ large lifts must therefore lie outside all stopped spare intervals for large $X$.

The [strengthened interval lemma](../round9/transfer.md#necessity) gives at least $\delta(V_i)-1+e(V_i)$ complete tortoise lifts inside each of these disjoint intervals. Above the stops the balance increases by at most $a_*$, since stopped units have nonpositive balance. The total number of lifts is $\delta(U)$. Subtraction gives the key strict saving
$$
 E_* \le m+a_*-(c/2)t/l\le m-(c/3)t/l. \tag{3}
$$
This budget includes even the nonpositive stops, irrespective of their sizes.

## 4. The counting argument

Compress the full regions as in [the depth hierarchy](../round13/growth.md#2-counting-compressed-subtrees). Keep each unstopped spare, its type, and the attached stops. A virtual top has the remaining stops. A stopped spare need only supply its normalized class through order $k=1+2d$. Indeed crossing a spare towards the root consumes at most two coefficients, full operations preserve truncations, and we need only the linear residue at the root.

Here is the precise way to absorb the individual shifts. Use $F_i=G_{V_i}/z$ and normalize it by removing $z^{f_i}$ with $f_i=\lfloor [u]F_i/b_i\rfloor\ge0$, $b_i=H(V_i)$. This selects a unique representative through the required order. At each unstopped spare, the product of its immediate child series before applying the local formula has the form
$$
 z^wJ^j \prod_{\rm stops} F_i\prod_{\rm upper}F_B .
$$
The products here are over directly attached stops and directly attached unstopped spares after compression. Replace $w$ by $w'=w+\sum_{\rm stops} f_i$ and use the normalized stop series. The count at this vertex is at least
$$
 (1+w')\prod_{\rm stops} b_i\prod_{\rm upper}H(B).
$$
This follows by taking the first coefficient of $z$ times the original product, using nonnegativity, and the second coefficient is at least the first if that is the row used. The exponent $j$ counts suppressed full vertices of type $(2,3)$. In the whole tree their number is at most the number of spares by nonnegative total balance, hence $O(t)$. To see the last bound, each original spare has count at least twice the product of its original child counts. In the [local table](../round8/upper.md#1-local-computations) this follows from $[u]F_B\ge H(B)$ for every nonempty positive child $B$, since the two endpoint cuts give $D_H(B)\ge2H(B)$. The first coefficient of $z\prod F_B$ is therefore at least twice the product of the constants and the second coefficient is at least as large. Full nodes multiply counts exactly, so $2^{\#\mathrm{spares}}\le A$. At the virtual top the full-region exponent and all removed shifts contribute only an integer to the binary ratio. They are irrelevant to the residue. Thus this data recovers $A$ and $D_H(U)\bmod A$, hence fixes one class of $p\bmod A$, containing at most $3X/A$ possible primes in the interval.

Set $\theta>0$ fixed. As in [the forest count](../round13/growth.md#3-the-exceptional-set-estimate), for fixed $m,a_*$ the upper plane forest has at most $4^{a_*}$ shapes, and $O(t)$ choices of type and $j$ at each vertex. Bound $1/A$ by $(2X)^\theta A^{-1-\theta}$ and sum over each $w'$ at cost $\zeta(1+\theta)$. Each stop is assigned to one of $a_*+1$ locations. Within each location they form a multiset. No repeated entry has multiplicity greater than $1+2a_*$ by the prime order bound, so passing to ordered lists costs a factor at most $(1+2a_*)^m/m!$. This uses $j!\le (1+2a_*)^j$ at every multiplicity $j$. Include the defect of each stop in its data. The number of ordered nonnegative defect lists with sum at most $m$ is at most $4^m$.

By (2) and the prime number theorem, uniformly under (3),
$$
 \prod_i Z_{e(V_i)}(\theta)
 \le C_{d,\theta}^{m}\exp\big((1+\theta)E_*(l+O(1))\big).
$$
Indeed $e(V_i)\le m=O(t/l)$ and the $m$th prime after seven is $O(t)$. All shape and location costs and the sum over $m,a_*$ are $\exp(o(t))$ at fixed $d,\theta$. Also $\log(m!)=ml+o(t)$ uniformly since $m\asymp_c t/l$ by (3). Combining these estimates, the logarithm of the prime count is bounded by
$$
 t+\theta t-ml+(1+\theta)E_*l+o(t)
 \le t-(c/3)t+\theta(t+ml)+o(t).
$$
Choose a sufficiently small fixed $\theta$ depending on $c$ and the absolute upper bound on $ml/t$. This proves (1).

The argument uses no restriction on the original depth. It truncates only the part of the tree deciding the expensive lifts, retaining sufficiently many coefficients at each stop. Counting the repair cost term by term without the global inequality (3) would lose the factorial saving.

## 5. Quantitative consequence

Let $D_0\ge1$ be an absolute constant such that $ml\le D_0t$ for large $X$, independent of fixed $d$ by the original uncapped bound and the $O(l^8)$ additional stops. Take $d=\lceil 8C_0/c\rceil+1$ and $\theta=c/(12(1+D_0))$. The counting argument still proves a fixed power saving whenever the lemma's class bound holds at
$$
 k=1+2d,\qquad h=2+2d,\qquad \eta=\theta/2
$$
and the absolute length constant needed in the repair. Indeed this is precisely the bound used for dyadic summation in (2), and the final exponent is at most $1-c/4+o(1)$.

Hence $X^{1-o(1)}$ prime hits at coefficient $c$ force a sequence of at least $x^{1+\eta}$ classes at these parameters. The $K-2=1+2d$ large projections in the lemma give order-two classes with excess exponent at least $\eta/6^{1+2d}-o(1)$. The unit projection gives order-one excess arbitrarily close from below to $\gamma/(2+\gamma)$ for every $0<\gamma<\eta/6^{1+2d}$, so
$$
 \beta\ge\frac{\eta}{3\cdot6^{1+2d}}\ge c\exp(-O(1/c)).
$$
The prime count hypothesis here concerns height. For cardinality one can first decrease $c$ by a factor two and absorb that change in the absolute constant.

## 6. Finite checks

Run [growth.py](growth.py) with Python 3.9 or newer to reproduce [the output](growth.txt). It tests the capped stopping rule at every length cutoff and depth cap zero through two on all normalized words through length eight satisfying the two positivity tests and unit binary residue. It also includes a length-43 example with a defect-three spare repaired by markers of counts 11, 13 and 17. The 291,471 frontier tests include 10,934 occurrences of nonunit stops and 96 of tortoise-nonpositive stops.

Separate checks perform 28 repair joins, including a chain beginning at defect five, and 45,828 formal shift projections from actual word coefficients. For each projection they test the linear-coefficient identity, the decrease from an order bound of three to two, and uniqueness of the normalized input through order four given the child through order three at fixed mode. The finite tests do not establish any asymptotic estimate or supply a numerical cutoff.
