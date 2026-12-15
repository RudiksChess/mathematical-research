# One reduced class gives both lower bounds

This is a self-contained verification of the word construction in [Round 8](../round8/construction.md). The counting step here uses only an elementary dyadic prime bound, proved below. Finding a prime **row index** in the specified class is a separate arithmetic problem.

## Statement

On a finite totally ordered alphabet let $H,T$ be the numbers of preimages of a target under hare and tortoise respectively. Write $\mathcal J_n$ for the set of $T$ on targets having $H=n$ in which every letter present occurs twice. For a nonempty target $U$ using each letter at most twice put
$$
 D_F(U)=\sum_{BC=U} F(B)F(C),\qquad F\in\{H,T\},\qquad F(\varnothing)=1.
$$
Both end cuts are included.

Let $r\ge1$ be an integer. Choose odd integers $a_1,\ldots,a_r$, each equal to $5$ or at least $9$, and put
$$
 A=\prod_i a_i,\qquad d(a)=(a^2+6a+1)/4,\qquad D=\sum_i (A/a_i)d(a_i).
$$
For every $k_i\ge0$ and $c\ge2$, all integral, there exists such a $U$ with
$$
 H(U)=A,\qquad D_H(U)=D+A(2\sum_i k_i+c),\qquad T(U)=\prod_i(a_i+4k_i). \tag{1}
$$
There is a double-occurrence target with counts $(D_H(U),T(U))$. If the $a_i$ are pairwise coprime, $4D\equiv A/a_i\bmod a_i$ for every $i$, so $(D,A)=1$. Indeed $4d(a_i)\equiv1\bmod a_i$ and every other summand in $4D$ contains the full factor $a_i$.

Suppose
$$
 n\equiv D\bmod A,\qquad n\ge 2D+4A,\qquad Y=\frac n{8Ar}>\max_i a_i .
$$
For $Y$ sufficiently large with an absolute threshold, $\mathcal J_n$ contains at least
$$
 \frac{(c_0Y/\log Y)^r}{r!} \tag{2}
$$
distinct values, all at least $Y^r$, with an absolute $c_0>0$. These values already come from (1) with $D_H(U)=n$.

## 1. Cuts and boundaries

In either stack map read the input from left to right, popping to the output while the top is smaller than the next input letter for hare, or at most that letter for tortoise. Push the letter and empty the stack at the end. At the first maximum for hare or last maximum for tortoise the stack is cleared immediately before pushing. That maximum stays until the end. If its position splits the input as $B m C$, the output is $S(B)S(C)m$ for the corresponding map $S$. Thus a target ending below its maximum has count zero. For a maximum $m$ of $Wm$,
$$
 F(Wm)=\sum_{UV=W} F(U)F(V)
$$
with the restriction $m\notin U$ for hare or $m\notin V$ for tortoise. Each preimage has one such split, and each choice of the two preimages and cut gives one input because the map preserves length and content. In particular, a hare target of positive count must have all copies of its maximum consecutive at the end. This follows by applying the restriction recursively to the right factor if a maximum remains.

For $j\ge0$ sum products of $F$ over cuts of $W$ into $j+1$ successive factors, allowing empties, and denote this sum by $C_j^F(W)$. Write $G_W^F=\sum_{j\ge0}C_j^F(W)u^j$ and $z=(1-u)^{-1}$. Thus $C_0^F=F$, $C_1^F=D_F$, and $G_\varnothing^F=z$. Suppress the superscript for identities valid under either rule.

For a fresh maximum $m$ above every letter of $W$,
$$
 G_{Wm}=z(G_W-F(W))/u,\qquad F(Wm)=D_F(W). \tag{3}
$$
Indeed, strip $m$ from the last nonempty factor and use the root split to replace its remainder by two possibly empty factors. For $i+1$ slots up to and including that last nonempty one the sum is $C_{i+1}^F(W)$. Trailing empty slots contribute the factor $z$. With two consecutive fresh copies one has
$$
 H(Wmm)=C_2^H(W),\qquad T(Wmm)=D_T(W). \tag{4}
$$
The first root cut for hare takes any prefix of $W$ on the left and the suffix with one appended $m$ on the right. For tortoise only the cut immediately after the first $m$ is allowed.

If nonempty $B,C$ have no positive contiguous factor of $BC$ meeting both sides of their boundary, then
$$
 G_{BC}=(u/z)G_BG_C,\qquad G_{BCm}=G_BG_C \tag{5}
$$
for a fresh maximum $m$. Place the dividing cut right after the last nonempty left slot. Forbidding trailing empties on the left divides its series by $z$, and the dividing cut costs $u$. The right slots may start with empties. Since $F(BC)=0$, (3) gives the second equality. This works simultaneously for both rules whenever the last letter of $B$ exceeds every letter of $C$. It suffices to take disjoint alphabets with all of $B$ higher than $C$. Such ordered joins are always available by increasing relabeling of each block separately, since all stack comparisons are preserved. The extra maximum is new each time.

For letters of $P,Q$ strictly below $v$ the tortoise rule also gives
$$
 T(PvQv)=T(Pv)T(Q),\qquad G^T_{PvQv}=G^T_{Pv}G^T_Q. \tag{6}
$$
The root cut must be at or after the first $v$, and a longer left factor ends below its maximum. In weak cuts with the two copies together, applying this count identity inside their factor gives $G^T_{Pv}T(Q)$, including all trailing empties. In cuts separating them, the first copy must end its factor. The sum is $(u/z)G^T_{Pv}G^T_{Qv}$ by placing the dividing cut there. Adding and using (3) gives (6), including $P$ or $Q$ empty.

## 2. Seeds and repetition

A singleton and an equal pair have series $z^2,z^3$ under both rules. For the pair each nondecreasing choice of two slots contributes one. For every integer $c\ge2$ make a block of series $z^c$ and length $c-1$. Start with a singleton for $c$ even or equal pair for $c$ odd. Repeatedly surround the current block $B$ by $x,y$ with $\max B<x<y$, both new. By (5) each such step multiplies its series by $z^2$.

On polynomials in $z$, (3) acts linearly by $z^j\mapsto z^2+\cdots+z^{j+1}$ for $j\ge1$. Hence the increasing two-letter target has both series $z^2+z^3$. For $a$ in the statement put $h=(a+1)/2$. Multiply this series by $z^{h-3}$ using (5) with the preceding block if $h-3\ge2$, doing nothing if $h-3=0$. These cases exhaust the allowed inputs. Call the result $Y_0$, with series $z^{h-1}+z^h$ and both counts two. Appending a fresh maximum $v$ gives $W=Y_0v$ with both counts $2h-1=a$. Both binary sums are
$$
 \sum_{j=2}^{h}j+\sum_{j=2}^{h+1}j=h^2+2h-1=d(a).
$$
Indeed the linear coefficient in $u$ of $z^j$ is $j$.

At each repetition write the current word as $Yv$ with $Y$ nonempty below its unique maximum $v$. Replace it by $vYvm$ with $m>v$ new. Only $v$ acquires a second copy, and the new maximum is unique. No positive hare factor can cross $v\mid Yv$. A crossing ending inside $Y$ ends below its maximum, and one ending at the second $v$ has separated maximal letters. Thus (5) multiplies the hare series by $z^2$. Its count stays $a$ and its binary sum rises by $2a$. For tortoise compare the prefixes obtained by deleting the final maximum before and after. By (6),
$$
 G^T_{vYv}=z^2G^T_Y.
$$
The prefix count stays two, so its binary sum rises by four. By (3) this is the increment of the full tortoise count. These arguments apply at every repetition, including the first one.

Use $k_i$ repetitions on the $i$th seed and join all resulting blocks and one block of series $z^c$ by (5). Counts multiply and the linear coefficient of the product is the sum of the individual linear coefficients times the other constant terms. This proves (1).

## 3. Completion, including no singletons

Take any nonempty $U$ with multiplicity at most two. List its singleton labels in increasing order. If their number is odd, start $C$ at the least one. Otherwise start with two copies of a new minimum, even if the list is empty. In either case take the remaining labels in increasing pairs $x<y$, surrounding $C$ by $x,y$ as in Section 2. Thus $C$ is nonempty with $H(C)=T(C)=1$. This use of labels already present in $U$ causes no interference with the following boundaries. If necessary first relabel to leave room for the new minimum.

Choose new letters $\max(U C)<v<m$. Every label in
$$
 vUvCmm
$$
occurs exactly twice. By (4) its hare count is the sum over three slots on $vUvC$. The boundary after the second $v$ cannot be crossed, since all of $C$ is lower. For hare the first boundary $v\mid Uv$ cannot be crossed either, as in Section 2. This forces the three slots $v,Uv,C$ without empties, giving $D_H(U)$. The tortoise sum in (4) has two slots, necessarily $vUv,C$ by the second boundary, giving $T(U)$ by (6). No positivity assumption on $U$ was used.

## 4. Many large values

Here is an elementary proof that $[Y,2Y]$ contains at least $c_0Y/\log Y$ primes for all sufficiently large real $Y$. Put $\vartheta(t)=\sum_{p\le t}\log p$ over primes. For integers $j\ge1$, primes in $(j,2j]$ divide $\binom{2j}{j}\le4^j$. Iterating this upper bound from $N$ to $\lceil N/2\rceil$ until reaching one gives $\vartheta(N)\le 2N\log2+O(\log N)$, since the sum of the rounded upper arguments $\lceil N/2^i\rceil$ for $i\ge1$ through that point is at most $N+O(\log N)$.

Now $N=\lfloor Y\rfloor$. In $\binom{2N}{N}$ each prime contributes at most $\log(2N)$ to its logarithm, since each prime power at most $2N$ contributes either zero or one to the factorial valuation difference. Primes larger than $\sqrt{2N}$ occur at most once and none in $(2N/3,N]$ occur for large $N$. Comparing with $4^N/(2N+1)\le\binom{2N}{N}$ yields
$$
 \vartheta(2N)-\vartheta(N)
 \ge 2N\log2-\vartheta(2N/3)-O(\sqrt N\log N)
 \ge (2\log2/3-o(1))N.
$$
The primes counted lie in $[Y,2Y]$.

Independently choose any such prime $q_i$ for each $i$. Exactly one of $e_i=1,3$ makes $e_iq_i\equiv a_i\bmod 4$. Set
$$
 k_i=(e_iq_i-a_i)/4,\qquad c=(n-D)/A-2\sum_i k_i .
$$
These are integers, $k_i\ge0$, and $2\sum_i k_i\le3rY=3n/(8A)$. As $(n-D)/A\ge n/(2A)+2$, this leaves $c\ge2$. The resulting tortoise value is $\prod_i e_iq_i\ge Y^r$. Removing all factors of three recovers the multiset of the $q_i$, since $Y>5$. Repetitions among these primes are harmless and each multiset has at most $r!$ orderings. This proves (2).

In particular suppose $y=\max_i a_i=(\log X)^{1+o(1)}$, $A=X^{1/2+o(1)}$ and $r\sim\log X/(2\log\log X)$. Then $D/A=O(ry)$, and for **any** $n\in(X,2X]$ in the indicated class the size hypotheses hold eventually. We have $\log Y\sim(\log X)/2$. The logarithm of (2) is at least
$$
 r\log Y-O(r\log\log Y+r\log(2r))
 =\left(\frac14+o(1)\right)\frac{\log^2 n}{\log\log n}.
$$
The same lower bound holds for the logarithm of each exhibited value. This simultaneous conclusion needs just one reduced class at each scale.

## 5. The maximizing primorial already leaves a gap

For $X$ large let $t=\log X$, $l=\log t$, and use the [primorial objective of Round 9](../round9/inverse.md)
$$
 S(j)=\sum_{i=1}^j\log p_i,\qquad \Psi_1(t)=\max_{j\ge0} j(t-S(j)),
$$
where $p_i$ is the $i$th prime and $S(0)=0$. Choose **any** maximizing $j$. With $a_1,\ldots,a_r$ the primes $p_5=11$ through $p_j$, the modulus and residue in the statement satisfy
$$
 r=j-4\sim \frac{t}{2l},\qquad
 \log A=\frac{t}{2}-\Theta(t/l),\qquad (D,A)=1. \tag{7}
$$
For **every** $n\in(X,2X]$ in this residue class, there is a set of distinct values in $\mathcal J_n$ whose log cardinality and minimum log value are both at least
$$
 \Psi_1(\log n)-O(\log n). \tag{8}
$$
Thus the maximizing index itself can be used whenever the arithmetic step covers moduli up to $\sqrt X/(\log X)^B$ for some fixed $B$.

To prove this, the dyadic estimate in Section 4 and the bound on $\vartheta$ give $\pi(x)\asymp x/\log x$. For the upper bound count primes below $\sqrt x$ trivially and charge each of the others at least $(\log x)/2$ in $\vartheta(x)$. Inverting at small and large constant multiples of $i\log(2i)$ gives $p_i\asymp i\log(2i)$. In particular $\log p_i\sim\log i$ and $S(j)\sim j\log j$ by summation.

The maximum is finite and $j\to\infty$ as $t\to\infty$, since any fixed index is eventually beaten by its successor. Comparing with both neighbors gives
$$
 S(j)+(j-1)\log p_j \le t\le S(j)+(j+1)\log p_{j+1}.
$$
Hence $t\sim2j\log j$ and $j\sim t/(2l)$. Subtract $2S(j)$ throughout. The lower bound becomes
$$
 \sum_{i=1}^j\log(p_j/p_i)-\log p_j\gg j,
$$
because $p_i\le p_j/2$ for all $i\le c_1j$ with some fixed $c_1>0$ by the two-sided estimate on $p_i$. The upper bound is
$$
 \sum_{i=1}^j\log(p_{j+1}/p_i)+\log p_{j+1}
 =\int_2^{p_{j+1}}\frac{\pi(v)}v\,dv+\log p_{j+1}=O(j).
$$
Indeed the integral over $v\le\sqrt{p_{j+1}}$ is $O(\sqrt{p_{j+1}})$ and the rest is $O(p_{j+1}/\log p_{j+1})$. Now $A=e^{S(j)}/210$, giving (7).

Here $y=p_j=O(t)$, so Section 4 applies. We have $\log Y=t-S(j)+O(l)$ and $r=j-4$. Taking logs in (2) and using $jl=O(t)$ gives the lower bound
$$
 r\log Y-O(rl)=j(t-S(j))-O(t)=\Psi_1(t)-O(t).
$$
The minimum log value has the same bound. If $j'$ maximizes at $\log n$, then $\Psi_1(\log n)-\Psi_1(t)\le j'\log 2=O(t/l)$ by the same maximizing-index estimate. This proves (8).

With the ordinary prime number theorem one can sharpen (7) to
$$
 \log A=t/2-(1/4+o(1))t/l. \tag{9}
$$
Indeed the analogous integrals through $p_j$ and $p_{j+1}$ are each asymptotic to $j$ by $\pi(v)\sim v/\log v$ and $\int_2^x dv/\log v\sim x/\log x$. The two neighboring comparisons then squeeze $t-2S(j)$ to $(1+o(1))j$.

## Checks

Run [offsets.py](offsets.py) with Python 3.9 or later. Direct stack simulation agrees with the inverse recurrence on all 39,502 nonempty targets through length seven on initial integer alphabets using every label once or twice. The program checks completion for all 532 through length five, the two wrap identities through cut order three for all 82 nonempty prefixes through length four, and (1) with completion in 276 examples including repeated factors. The checks are finite and independent of the prime-row existence question.
