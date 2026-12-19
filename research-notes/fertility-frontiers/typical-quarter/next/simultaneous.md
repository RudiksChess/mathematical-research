# One set of primes for many multiplicities in the joint stack-sorting spectrum

Research manuscript for internal review. Developed with OpenAI Codex. New arguments here are on paper. The analytic input is identified in §5. No external review or priority claim.

## 1. Statement

A word is a finite string of totally ordered symbols. Recursively sort the two sides of its first maximum (hare) or last maximum (tortoise), concatenate the outputs, then append the maximum. Both maps fix the empty word. Let $H,T$ count distinct inputs producing the given target. Let $J_k(p)$ consist of the distinct $T$ at $H=p$ on words in which each symbol used occurs exactly $k$ times. Write $M_k(p)=\max(\{0\}\cup J_k(p))$. Use natural logarithms.

**Theorem.** Put $t=\log X$, $L=\log t$, and
$$
 B(X)=\frac{t^2}{4L}+\frac{1+\log 2}{4}\frac{t^2}{L^2}.
$$
For all sufficiently large $X$, there are at least $\sqrt X$ primes in $(X,2X)$ for which **simultaneously for every** $2\le k\le t/(3L)$ the row contains at least $\exp(b_k)$ distinct entries each at least $\exp(b_k)$, where
$$
 b_k=B(X)-\tfrac12 kt-O(t^2/L^3+kt/L).
$$
For every prime $p$ in that interval and every $2\le k\le t$ the row is finite and
$$
 \log(1+M_k(p)),\ \log(1+|J_k(p)|)\le B(X)+o(t^2/L^2).
$$
All errors are uniform. Thus both normalized logarithms have the sharp upper limit $1/4$ on the scale $t^2/L$ for every fixed multiplicity, and even for any prescribed integer $k(p)\ge2$ with $k(p)=o(\log p/\log\log p)$. The second term matches for $k(p)=o(\log p/(\log\log p)^2)$. The lower result concerns a common exceptional sequence. It does not give a density-one law.

The innovation over [the double-occurrence result](https://doi.org/10.5281/zenodo.25266600) is a completion which retains a prescribed prime class across multiplicities. A single tortoise defect converts an unwanted derivative into a product. The resulting class admits simultaneous control of length and prime divisibility. The upper bound extends the two-scale argument there by truncating a repeated terminal run in the interval argument and bounding large shifts even when multiplicities grow.

## 2. Cut rules

For either count $F$, let $C_j(W)$ be the sum of the products of the counts over all decompositions into $j+1$ consecutive pieces, allowing empty pieces. Set $G_W=\sum C_j(W)u^j$, $D_F=C_1$, $z=(1-u)^{-1}$. We suppress the map when clear. A positive piece has nonzero count. The empty count is one. Every nonempty output ends in a maximum. In hare all occurrences of the maximum form a single terminal run. For a fresh maximum $m$ and $a\ge1$,
$$
 H(Ym^a)=C_a^H(Y),\qquad T(Ym^a)=C_1^T(Y),\qquad G_{Ym}=z(G_Y-F(Y))/u.
$$
Indeed the maxima in a hare input separate $a+1$ independent slots. In tortoise, outputting adjacent maxima forces all gaps after the first two input slots empty. Splitting the input at the maxima recovers the choices, including the positions of the cuts. For the series formula, remove the maximum from the last nonempty piece and prescribe a binary cut of its remainder. Summing over trailing empty pieces supplies $z$.

If no positive interval crosses $U|V$ for two nonempty words, then $G_{UV}=(u/z)G_UG_V$. Separate the cut after the last nonempty piece of $U$ and suppress trailing empties there. Thus appending a fresh maximum gives product $G_UG_V$. We call this a join and use $[U,V]_m=UVm$ when the last symbol of $U$ is larger than every symbol in $V$. This forces the boundary for both maps. A tight word has both series $z^{|W|+1}$. Constant words are tight by weak compositions, and joins preserve tightness. There is a tight word of every parameter $j=|W|+1\ge2$ with multiplicities at most two. Start with a singleton or a doubleton and join a higher singleton on the left repeatedly.

For tortoise alone, if $Y$ ends in its maximum $v$ and $B$ lies below $v$, then
$$
 G^T_{YBv}=G^T_YG^T_B.
$$
In a piece containing the last two maxima, the inverse split at the last maximum must cut its prefix just after the preceding maximum. This gives $G_Y^T T(B)$. When the two are separated the earlier one ends its piece, contributing $(u/z)G_Y^T G_{Bv}^T$. Their sum gives the result, including $B$ empty.

## 3. A prescribed joint family

For an odd prime $a\ge11$ put $h_a=(a+1)/2$ and
$$
 d_a=(a^2+6a+1)/4,\qquad e_a=d_a/a-(h_a+1)=(1-a^2)/(4a).
$$
For $a=5$ also put $h_5=3$ with the same formulas, using $12$ alone as prefix. The ordinary block $V_a=Bv$ has a fresh final maximum, both prefix series $z^{h_a-1}+z^{h_a}$, and length $h_a$. For $a\ge11$ construct $B$ by joining a copy of $12$ (series $z^2+z^3$) to a lower tight word of parameter $h_a-3$. In both modes the full count is $a$ and its binary sum is $d_a$, by the fresh maximum rule. The normalized excess $D_H/H-(|W|+1)$ is $e_a$. It is additive at joins.

Replacing $Bv$ with $vBvm$ for a fresh maximum $m$ multiplies the hare series by $z^2$, since no hare-positive piece crosses $v|Bv$. On deleting the terminal letter the tortoise series is likewise multiplied by $z^2$ by the repeated-maximum rule. Hence after $j_a$ replacements we have
$$
 H=a,\quad T=a+4j_a,\quad D_H=d_a+2j_a a,\quad |V_a|=h_a+2j_a.
$$
The excess is unchanged. Each old maximum is used at most twice.

Use also a special odd prime $s\ge 11$ and define $e_s^*=-(s+1)/2+1/s$. Put $P= s\prod_{a\in I}a$ with $I$ a nonempty set of distinct ordinary primes different from $s$, and
$$
 C=P(1+e_s^*+\sum_{a\in I} e_a).
$$
This is an integer coprime to $P$, since $C\equiv P/s\pmod s$ and $4C\equiv P/a\pmod a$. For now suppose $k\ge3$, $|I|\ge k-1$, $s\ge k+7$ and the largest $k-2$ ordinary primes are at least $2k+11$. Let these $k-2$ largest primes be the gap set $I_g$ and let $I_f=I\setminus I_g$. Only the free indices in $I_f$ receive replacements.

**Completion lemma.** If $n=C+P N$ with $k\mid N$ and
$$
 N/k\ \ge\ 20\big(s+\sum_{a\in I}a+\sum_{a\in I_f}j_a+k\big),
 \tag{C}
$$
then $J_k(n)$ contains $2^{k-2}\prod_{a\in I_f}(a+4j_a)$.

Construct a word
$$
 W=Xm^k,\quad X=UC_0\,v\,B_1v\,B_2v\,\cdots B_{k-1}v,\quad U=[R,V]_h
$$
with $m>v>h>z_1>z_2$ above all other symbols. Here $V$ is the join of the free blocks on successively lower disjoint alphabets, using fresh join roots. $C_0,R$ will be tight, with $R$ ending above $V$ and $C_0$ ending at $z_1$.

* The special gap is $B_1=[z_1^{k-1},F]_h$. To form $F$ take a tight word $Q$ of parameter $s-k-3\ge2$ and write $F=yxQww$ with $w>y>x$ above $Q$, all low letters. Its hare series is $z^{s-k}(1+u^2z)$. Indeed $G_{yxQ}=u^2z^2G_Q$. For hare, $G_{Yww}=z(G_Y-H(Y)-uD_H(Y))/u^2+uzG_{Yw}$, by separating the cases of both copies in the last piece or a final singleton after the first copy. This gives the asserted series. For tortoise the three forced pieces of $yxQ$ have product one. Appending $w$ lowers the order from two to one, repeating it multiplies by $z$. Thus $T(F)=0$ and $D_T(F)=1$.
* Consequently $G^H_{B_1}=z^s(1+u^2z)$, $|B_1|=s$, $T(B_1)=0$, $D_T(B_1)=1$. The hare count of $B_1v$ is $s$, its binary sum is $s(s+3)/2+1$, and its excess is $e_s^*$.
* For each ordinary gap $B_i$ ($i=2,\ldots,k-1$) take a prefix as for $V_a$ with $a\in I_g$, ending at $h$. For $i=2$ specifically join $z_2^{k-1}$ on the left to a lower word of series $z^{h_a-1-k}+z^{h_a-k}$ at $h$. The lower word exists by joining $12$ to a tight word of parameter $h_a-k-3\ge2$. All these gaps have tortoise count two. Apart from the specified coincidences all low alphabets are disjoint.

**Filling the alphabet.** At this stage $v,m,h$ each occur $k$ times counting their designated positions. The letters $z_1,z_2$ each need one more copy. Let $d$ be the number of distinct low letters used by $V,B_i$, each used at most twice. Write $l\ge d+2$. Insert $l$ intermediate letters $z_2>y_1>\cdots>y_l$ above the low alphabet. Make $R$ starting from a fresh constant run of length $k$ above the low alphabet but below $y_l$. Join a right constant run successively at roots $y_l,\ldots,y_1$. Use $d$ such runs to fill all missing low copies. The remaining $l-d$ runs use fresh symbols below the starting run, each repeated $k$ times. Optionally replace two such runs by one symbol used once and $k-1$ times, respectively.

For $C_0$ use roots $(r_1,\ldots,r_{l+2})=(z_1,z_2,y_1,\ldots,y_l)$. Start by joining two fresh constant runs of length $k$ in descending order at $r_{l+2}$ and then join a third fresh such run on the right at $r_{l+1}$. Use labels below $y_l$. For $i=l,\ldots,1$, join the current word to $y_i^{k-2}$ at $r_i$. This works since $r_i>r_{i+1}>y_i$. Every intermediate letter occurs once in each chain as a root and $k-2$ further times. This construction uses precisely
$$
 |X|/k= d+4+l+1+(l-d)+3=2l+8
$$
letters in $X$, or $2l+7$ with the optional replacement. The four high letters here are $v,h,z_1,z_2$. All sufficiently large integers are attained. Explicitly $d\le s+\sum a+2\sum j_a+|I|$, so (C) suffices to choose $|X|=N$.

**Checking the counts.** The $k$ segments ending at successive copies of $v$ are separated by forced hare boundaries. The first has series $G_U^H G_{C_0}^H$. Hence
$$
 H(W)=[u^k]G_X^H=[u](1-u)^{k-1}G_{UC_0v}^H\prod_iG_{B_iv}^H
 =P(|X|+1+e_s^*+\sum e_a)=n.
$$
In tortoise $G_X^T=G_{UC_0v}^T\prod_iG_{B_i}^T$. Only the derivative on $B_1$ contributes, proving the formula for $T(W)=D_T(X)$.

**Multiplicity two.** Use the same free words for every $a\in I$ and take the special block $Fv$ with $F=yxQww$ as above but $Q$ of parameter $s-3$. This block has excess $e_s^*$ and tortoise count one. Join all these blocks and one additional tight word to form $U'$ of length $N$. The extra tight parameter is $N+1-(s+2)-\sum(h_a+2j_a+1)\ge2$ by (C). Now $D_H(U')=n$ and $T(U')=\prod(a+4j_a)$. Take a tight word $C'$ supplying all singletons of $U'$ exactly once. For an odd number of these start with the smallest, for an even number start with a doubled fresh minimum, and use successive increasing pairs as outer singleton and root around the current block. With fresh $x<y$ above both, $xU'xC'yy$ is double-occurrence. The forced hare split is $x|U'x|C'$ and the tortoise split is $xU'x|C'$. This proves the claim in this case too.

## 4. One congruence for the whole range

Let $K=\lfloor t/(3L)\rfloor$, $M=\operatorname{lcm}(1,\ldots,K)$. By the prime number theorem $\log M=O(t/L)$. Take the longest initial segment $I$ of the primes beginning at 5, skipping 7, for which
$$
 4t M\prod_{a\in I}a\le \sqrt X/t^4 .
$$
The ordinary block at 5 uses the unshifted prefix $12$, so the formulas hold also there. Let $y$ be the largest prime used. The prime number theorem gives $y\sim t/2$, since the next prime has logarithm $O(L)$ by Bertrand's postulate. Thus $y>K$ and every prime divisor of $M$ greater than three except possibly 7 is included in $P$. The sole uncontrolled odd prime divisor above three is now 7. To handle it, use one of two special primes $s$, in residues $1$ and $2$ modulo seven, both congruent to one modulo 12, both in $(2t,4t)$. Both exist by the prime number theorem in fixed progressions modulo 84. For modulus seven the special excesses are zero and $-1$ respectively. Therefore at least one choice makes $C$ nonzero modulo seven. For every odd ordinary prime $a>3$, $e_a$ vanishes modulo two and three, and so does $e_s^*$ with $s\equiv1\bmod12$. This settles all prime divisors of $M$. We have obtained
$$
 (C,PM)=1,\qquad PM\le\sqrt X/t^4,\qquad
 \log P=t/2+O(t/L).
$$
Here 5 is always free, and the prefix $12$ gives $h_5=3,d_5=14$ as required. The largest $k-2$ primes exceed $2k+11$ uniformly in our range: $\pi(2K+11)=O(t/L^2)$ while $r=|I|\sim t/(2L)$. The free set is nonempty.

For a prime $p$ in $(X,2X)$ congruent to $C$ modulo $PM$, take $N=(p-C)/P$. Then $M\mid N$ and $N\sim p/P$ uniformly since $|C|/P=O(t^2)$. For every free $a\in I$ choose independently a prime $b_a\in[Y,2Y]$, where $Y=X/(1000PKr)$. Choose $c_a\in\{1,3\}$ such that $c_a b_a\equiv a\bmod4$ and take $j_a=(c_a b_a-a)/4$ when the index is free. Then $0\le j_a\le 2Y$ and (C) holds for large $X$. Thus, for $f=r-k+2$ free indices, the products are all at least $Y^f$. Stripping factors of two and three recovers the prime multiset, so at most $f!$ ordered free choices give any one product. The prime number theorem gives logarithmic cardinality at least
$$
 f\log Y-O(f\log t)=(r-k+2)(t-\log P)-O(t).
$$

Write $v=\log P=t/2+O(t/L)$. The standard prime number theorem with remainder gives $r=v/\log v+v/\log^2 v+O(v/\log^3 v)$ since the special prime contributes $O(L)$ logarithmic cost and finitely many small primes are excluded. Expanding,
$$
 r(t-v)=v(t-v)\left(\frac1L+\frac{1+\log2}{L^2}+O(L^{-3})\right)=B(X)+O(t^2/L^3).
$$
Here the first-order displacement cancels through $v(t-v)=t^2/4-(v-t/2)^2$. For the full stated range $k=O(t/L)$ the replacement of $k(t-v)$ by $kt/2$ costs $O(kt/L)$, which must be retained in the uniform error.

## 5. Analytic input

We use the following distribution statement. Every reduced residue class modulo $3\le Q\le\sqrt X/(\log X)^4$ contains at least $\sqrt X$ primes in $(X,2X)$ for large $X$. We use the same analytic input as [Paper IV, §4](https://doi.org/10.5281/zenodo.25266600), explicitly separated here so the combinatorial implications are independent of its status. The [Dudek–Grenié–Molteni estimate, Theorem 1.2](https://arxiv.org/pdf/1606.08616v2#page=2) under Dirichlet GRH applies with center $3X/2$, half-width $X/2$. Its two sufficient right sides are respectively $O(X/t^3)$ and $O(\sqrt X\log t/t^3)$, smaller than $X/2$ and $\sqrt{3X/2}$. We rely externally on the [compact Dirichlet formalization](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) and [Sutherland's verification report](https://math.mit.edu/~drew/shortgrh/) for this zero hypothesis. We do not independently verify that project here. One can read the prime lower assertion as conditional on the stated distribution input. Without any prime distribution in growing moduli the construction still proves the same simultaneous lower bounds for **all integers** in the specified progression in $(X,2X)$.

Applying the input with $Q=PM$ proves the claimed number of primes.

## 6. Localization with arbitrary terminal runs

Fix a $k$-uniform target $W$ at a prime $p$ with $T(W)>0$. For either map two overlapping positive intervals have positive union. Indeed suppose $AB,BC$ are positive with $B$ nonempty. Induct on $|C|$. If $B$ ends at the maximum of $BC$, append the rest of that terminal run for hare, or the intervening positive gaps followed by copies of the maximum for tortoise. This preserves positivity of $AB$. Otherwise $AB$ lies below the maximum of $BC$. In an inverse decomposition of $BC$ before its first maximum, the slot containing the last letter of $B$ is a suffix of $B$ followed by a proper prefix of $C$. Merge that slot with $AB$ by induction and empty all earlier slots. This supplies an inverse for the union. Singletons are positive, so maximal positive intervals (blocks) partition a word, and positive cuts refine them. Consecutive blocks meet at strict descents. Otherwise attach an inverse tree for the first to the first postorder leaf of an inverse tree for the second, on the equality-allowing side (right for hare, left for tortoise). Here inverse trees have the chosen maximum at each root, and reading their left and right subtrees then their root gives the output. All new child inequalities hold since the left block ends in its maximum. This would merge the blocks.

Let $\delta$ be ascents minus descents, ignoring ties. Make a hare tree of intervals by stopping at constant runs, and at $E=Ym^a$ with $Y$ nonempty below $m$ taking the $r$ hare blocks of $Y$ as children. Set $\Delta=a+1-r\ge0$ and call the node spare if positive, full otherwise. Set $\Delta=0$ at leaves. Then
$$
 H(E)\ge \binom{a+1}{r}\prod H(E_i),\qquad
 \delta(E)=\sum\delta(E_i)+2-r .
$$
The former follows by slot placement with equality for full nodes. Thus $H(E)\ge2^{\delta(E)}$ by induction, and any antichain has product of counts at most the root count.

For the tortoise tree, split off a repeated maximum as $YBm\mapsto(Y,B)$ with $Y$ ending in $m$, or split at the two blocks before a unique maximum when the prefix is not positive. These steps multiply series and add balances. Stop at singletons or the empty word. The remaining operation is a lift $Y\mapsto Ym$ at a fresh maximum with positive nonempty $Y$. It increases balance by one. Hence there are precisely $\delta(W)\le\log_2 p$ lifts. Each multiplies the count by at most the length of its node. Indeed positive tortoise series are polynomials in $z$ with nonnegative coefficients of degree at most length plus one, by the product rules and the lift rule $z^i\mapsto z^2+\cdots+z^{i+1}$. Evaluate at $z=1$.

**Interval lemma.** Every spare hare node $E$ contains at least $\delta(E)-1$ complete tortoise lifts.

Keep only the interval $I=[a,b)$ ending with the **first** copy of its terminal maximum $m$, retaining $\delta(I)=\delta(E)$. If there is a preceding symbol $x$ it is at least $m$. Indeed ascend until a left sibling occurs. If $x<m$ that whole sibling lies below $m$ and fits into a spare slot of $E$ before its children, contradicting maximality of sibling blocks. Thus no positive tortoise interval starting before $a$ ends strictly inside $I$, as every proper prefix ends below $m$.

Take the smallest tortoise node covering $I$. If it starts earlier it must end at $b$, since otherwise it either splits inside $I$ in violation of the exclusion, or has a smaller child containing $I$. It must then have $x=m$ and the repeated-maximum split gives the prefix of $I$ without $m$ as one child. That child has balance $\delta(E)-1$. If the minimal node starts at $a$ and ends at $b$, all $\delta(E)$ lifts are present. Otherwise it splits inside $I$. The split cannot be at a repeated maximum, as that would put a letter at least $m$ strictly before the first $m$ within $I$. Thus it separates two blocks at a descent. Retain the left child and iterate on the suffix inside the right child. The suffix still ends at its unique maximum. This partitions $I$ into complete nodes separated by descents, whose balances sum to at least $\delta(E)$.

Follow the unique prime-count child at full nodes to the first spare $V$. All off-path children have count one and nonpositive balance. If $V\ne W$, the root is full with $k+1$ children, so $\delta(W)\le\delta(V)-(k-1)$. The interval lemma implies $k=2$ in this case and puts every lift inside $V$. This containment and $\delta(W)\le\delta(V)$ hold also if $V=W$.

## 7. Uniform upper estimate

Put $F_E=G_E^H/z$ and let $S_j$ drop the first $j$ coefficients, shifting down. Use coefficientwise order. At a nonconstant node with $B=\prod_i F_{E_i}$ the forced boundaries yield $G_Y^H=u^{r-1}z B$. Classifying the last nonempty piece by the number of maxima in it gives
$$
 F_E=S_a(G_Y^H)+u\sum_{i=1}^{a-1}G_{Ym^i}^H.
$$
When the last piece contains fewer than $a$ maxima it is just a run, as the target ends with exactly these consecutive copies. When it contains all $a$, deleting them opens $a$ cuts. Hence $F_E\succeq S_\Delta(zB)\succeq zB$ since $zB$ has nondecreasing coefficients. Leaves have $F=z^a$. For $k\le t$ induction gives $F_E\succeq z^{|E|/k}$ by $a\le k$, and spare nodes satisfy $H(E)\ge |E|/k$ by keeping at least the degree-one coefficient of $z^{1+|Y|/k}$. This already bounds $|V|\le kp$, proving finiteness.

For a prime $q$ use the order $\min_j(j+\nu_q([u^j]F))$, taking $\nu_q(0)=\infty$. Products have order at least the sum and sums at least the minimum. A shift loses at most its index. Thus
$$
 v_q(F_E)\ge\sum_i v_q(F_{E_i})-\Delta.
$$
For the extra terms in the recurrence this follows by induction on the terminal run length $i$, even when $Ym^i$ is not positive. Indeed $S_i(u^{r-1}zB)$ loses at most $\max(0,i+1-r)$ and multiplication by $uz$ causes no loss.

Write $s_0=\lfloor t^{1/10}\rfloor$, $Z=4k(s_0+1)(2X)^{1/(s_0+1)}$. A node of length exceeding $Z$ is large. For each node below or equal to $V$, let $b_E$ sum $\Delta$ over strict ancestors through $V$ and put $d_E=b_E+\Delta(E)$. Keeping constant terms of siblings gives $p\ge[u^{b_E}]F_E$ by the shift inequality. For a large node even $d_E\le s_0$: otherwise at an internal node one gets
$$
 p\ge [u^{d_E}] z^{1+|Y|/k}
 \ge (|Y|/(k(s_0+1)))^{s_0+1}>2X,
$$
since $|Y|\ge|E|-k$. Large leaves are impossible. Large spares with given $b_E$ form an antichain and each costs at least $Z/k$ in the product, so their total number $b$ is $O(s_0^2)$. If $V$ is small then $\log T(W)=O(t\log Z)=O(t^{19/10})$. Otherwise stop at each first unit (count one) or small spare below $V$. Let $m_1,m_2$ count stopped spares with $b_E=1$ and $b_E\ge2$, respectively, and let $P_0$ be the product of their counts. Set $U=\log(p/P_0)$.

Charge each stopped unit to its nearest large spare ancestor. If $l_E$ is the total charged length, the same shift inequality gives
$$
 p\ge P_0[u^{d_E}]z^{l_E/k}\ge P_0(l_E/k)^{d_E}/d_E!,
 \qquad l_E\le k d_E\exp(U/d_E).
$$
Indeed expand from $E$ through full nodes to its charged units and next spares. Keep the indicated powers at those units, and the counts at the next spares and at siblings above $E$. The antichain bound pays for every stopped spare exactly once in these retained subtrees. Consequently any large spare with $d_E\ge i$, $i=1,2$, satisfies $\log|E|\le U/i+O(t^{9/10})$. All units beneath it are charged there or deeper. Small spare stops contribute at most $O(tZ)$ letters since $m_1+m_2\le\log_2 p$. Internal nodes add at most $k$ letters each, with at most $b$ unary nodes and at most as many branching nodes as stops. These polynomial factors cost $O(\log t)$ in the logarithm.

Expanding balance to the stops costs at most $b$ plus the balances at stopped spares, since full nodes and units contribute nonpositively. By the interval lemma each stopped spare contains at least its balance minus one lifts. Thus at most $b+m_1+m_2$ lifts have length above $Z$. Stopping earlier at the first large spare with $d_E\ge2$ on each path similarly leaves at most $2b+m_1$ large lifts outside those earlier stops, counting crossing lifts as outside. Apply the length bounds for $i=1$ at $V$ and $i=2$ at those earlier stops. With small lifts costing $O(t^{9/10})$ each, we obtain
$$
 \log T(W)\le (m_1+m_2/2)U+O(t^{19/10}).
$$

Choose a prime divisor of each stopped spare count. All are smaller than $p$ by strict gain at $V$, so their order at $V$ is zero. Summing the order inequality shows that no prime appears more than $b s_0=O(t^{3/10})$ times, and in the first group no prime repeats since only the single shift at $V$ intervenes. For $m$ primes of multiplicity at most $D$, their log sum is at least $m\log y-Dy$ for $y\ge1$ by integrating $\log(y/x)$ on $(0,y)$. With $y=\sqrt t$ we get $m_1+m_2=O(t/L)$. Let $j=\lceil m_1+m_2/2\rceil$, and $S(j)$ the log product of the first $j$ primes. The $j$th prime is at most $C_1t$ for an absolute $C_1$ if $j>0$. Use $S(m_1)$ for the first group and $y=\sqrt{C_1t}$ in the second, allowing one extra $\log(C_1t)$ for rounding. Thus $\log P_0\ge S(j)-O(t^{4/5})$. We conclude
$$
 \log T(W)\le\max_{j\ge0}j(\log p-S(j))+O(t^{19/10}).
$$
For completeness, a maximizing $j>0$ satisfies $j\log q_j\le\log p-S(j)+\log q_j$ and $\log p-S(j)\le(j+1)\log q_{j+1}$ by neighboring comparisons, with $q_j$ the $j$th prime. The prime number theorem gives $j\asymp t/L$ and $j\log q_j=S(j)+O(j)$, hence $S(j)=t/2+O(t/L)$. The expansion of §4 with $v=S(j)$ now gives $B(X)+O(t^2/L^3)$, absorbing $t^{19/10}$. Finally $|J_k(p)|\le M_k(p)+1$. This finishes the proof.
