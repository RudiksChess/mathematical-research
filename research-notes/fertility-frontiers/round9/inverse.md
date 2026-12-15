# A primorial bound and a necessary congruence for large prime rows

Written proof for review, using the local and interval lemmas of [upper.md](../round8/upper.md), the unit-length estimate in [stability.md](../round8/stability.md), and the [construction](../round8/construction.md). All logarithms are natural.

Let $q_1,q_2,\ldots$ be the primes in order. For a fixed positive integer $R$ put
$$
 S_R(j)=\sum_{i=1}^j\log q_{\lceil i/R\rceil},\qquad
 \Psi_R(t)=\max_{j\in\mathbb Z_{\ge0}}j(t-S_R(j)).
$$
Thus $S_1(j)$ is the logarithm of the $j$th primorial. Write $t=\log N$ and $L=\log t$.

**Upper theorem.** Under the root hypotheses of [upper.md](../round8/upper.md) with $\max_q v_q(G_W^H)\le R$,
$$
 \log T(W)\le \Psi_R(t)+O_R(t^{7/4}). \tag{1}
$$
In particular this bounds $\log M(p)$ and $\log|\mathcal J_p|$ for a prime row, with $N=p$ and $R=1$. For fixed $R$,
$$
 \Psi_R(t)=\frac{t^2}{4L}+
 \big(1+\log(2R)+o(1)\big)\frac{t^2}{4L^2}. \tag{2}
$$
The error in (1) is smaller than $t^2/L^A$ for every fixed $A$. For bounded prime exponents on the binary cut index, Section 4 gives a matching lower bound. For primes, Section 5 gives an inverse theorem with a quantitative bound on the exceptional cofactor.

## 1. Four levels of the two trees

Use the hare tree and the tortoise lifts of [upper.md, Sections 1–3](../round8/upper.md). Set
$$
 s=\lfloor t^{1/4}\rfloor,\qquad Z=2(s+1)(2N)^{1/(s+1)} .
$$
Call a spare hare node large if its length exceeds $Z$. Stop at the first unit or first small spare on each branch. There are $b=O(s^2)$ large spares. Indeed, a large node has total strict-ancestor shift $\sum\Delta<s$ by the shifted cut bound. Large spares of any one such total form an antichain, each with hare count exceeding $Z/2$, so number at most $s+1$. In particular the large spares with at most one large spare ancestor number $O(s)$, since their total shifts are among $0,1,2$.

Index the stopped small spares by the number of large spare ancestors, grouping depths three and higher together. Denote the groups by $0,1,2,3$, the products of their hare counts by $P_i$, their total product by $P$, and put $U=t-\log P\ge0$. The antichain bound gives $P\le H(W)\le N$. Write $m_i$ for the group sizes for $i=1,2,3$. For group zero count only **losses** in $m_0$: a node $V$ is a loss when it contains fewer than $\delta(V)$ complete tortoise lifts. Here $\delta$ is the ascent-minus-descent balance. By the interval lemma, a loss contains exactly $\delta(V)-1$ lifts, has the form $Yv$ with a unique terminal maximum, is immediately preceded by another $v$, and $Y$ is a positive tortoise node. We still include every group-zero count in $P_0$.

### Length at each level

For $1\le i\le3$, every large spare having at least $i-1$ large spare ancestors has
$$
 \log |V|\le U/(i+1)+O(t^{3/4}). \tag{3}
$$
To prove this, charge each stopped unit to its nearest large spare ancestor, or to a virtual parent if none. Let $l_A$ be the total length charged to a real parent $A$. The product of the child $F$-series at $A$, where $F=G^H/z$, dominates $P_A z^{l_A/2}$ coefficientwise. Here $P_A$ is the product of stopped spare counts below $A$. This follows by descending through full nodes, retaining the unit bounds $F_E\succeq z^{|E|/2}$, and taking the constant term at the next spares.

Each spare operation dominates the product of its child series shifted down by one degree, by the local table in upper.md. It also dominates the unshifted product because the shifted term includes multiplication by $z$. Full operations dominate the unshifted product. Starting at $A$ and continuing up to the root, use the one-degree shift at $i$ spares including $A$, and the unshifted bound elsewhere. Retain the constant terms of siblings, whose product is at least $P/P_A$. This gives
$$
 2N\ge [u]F_W\ge P [u^{i+1}]z^{l_A/2}
 \ge P(l_A/2)^{i+1}/(i+1)! .
$$
Every real parent in the subtree rooted at $V$ has the requisite number of ancestors. The total stopped-unit length there is therefore $O((1+b)e^{U/(i+1)})$. There are at most $t/\log 2$ stopped spares altogether, each of length at most $Z$. In the truncated tree unary nodes are large spares, branching nodes number at most the number of leaves, and each internal node adds at most two letters. This proves (3) since $\log Z=O(t^{3/4})$.

The virtual parent has total charged length at most $4N/H(W)$ by the full-node formula for $[u]F/H$ in upper.md. Including this contribution gives
$$
 \log |W|\le V_*+O(t^{3/4}),\qquad
 V_*=\max\{t-\log H(W),U/2\}\le U . \tag{4}
$$

### Accounting for lifts

For $i=1,2,3$, truncate again at the $i$th large spare on each branch, retaining earlier stops. Every stopped spare in this new truncation contains at least $\delta(V)-1$ complete lifts, with no loss on the nonloss group-zero nodes. The balance inequality on the part above the stops adds at most $b$ to the sum of the stopped spare balances, since stopped units have nonpositive balance. Hence the number of lifts of length exceeding $Z$ outside the subtrees of the $i$th large spares is at most
$$
 2b+m_0+\cdots+m_{i-1}.
$$
Here “outside” means that the lift interval is not contained in any of those hare intervals. The two copies of $b$ allow for both the internal spares and the losses at the new stops. The total number of lifts exceeding $Z$ is at most $2b+\sum_{i=0}^3m_i$ by the original truncation.

These are cumulative bounds on nested sets of lifts. The corresponding upper bounds on logarithmic costs are, in decreasing order, $V_*,U/2,U/3,U/4$, each with an additive $O(t^{3/4})$ by (3)–(4). Summation by parts, or subtracting adjacent cost bounds and multiplying by the cumulative counts, yields
$$
 \log T(W)\le m_0 V_*+
 \left(\frac{m_1}{2}+\frac{m_2}{3}+\frac{m_3}{4}\right)U+O(t^{7/4}). \tag{5}
$$
Indeed there are $\delta(W)\le t/\log2$ lifts including the small lifts, whose logarithmic costs are $O(t^{3/4})$. The extra $O(bt)$ is also absorbed.

## 2. Counting the primes that pay for these lifts

From each of the $m_0$ losses choose its least prime divisor of $H(V)$, and write $A_0$ for their product and $C_0=P_0/A_0$. Full paths give exact additivity of root valuations, so each prime is chosen at most $R$ times. Thus $\log A_0\ge S_R(m_0)$. Moreover $P_0$ divides $H(W)$, since all paths from group zero to the root are full.

For $i=1,2,3$ choose one prime divisor from every count in group $i$. For each fixed prime its multiplicity in this selection is at most
$$
 K_1,K_2\ll_R s,\qquad K_3\ll_R s^2.
$$
Indeed, the valuation inequality summed up the paths allows at most $R$ plus twice the number of large spare strict ancestors in their union. For groups one and two those ancestors have at most one large spare ancestor themselves. We take the $K_i$ to be positive integer upper bounds of these orders.

Here is a useful estimate for $m$ primes each repeated at most $K$ times. Their product has logarithm at least
$$
 m\log y-Ky \qquad(y\ge1). \tag{6}
$$
The possible deficit is at most $K\sum_{1\le n\le y}\log(y/n)\le Ky$ by comparison with the integral from zero to $y$. Applying (6) with $y=t^{1/4}$ gives $\sum_{i=0}^3m_i=O_R(t/L)$. Put
$$
 j=\left\lceil m_0+\frac{m_1}2+\frac{m_2}3+\frac{m_3}4\right\rceil.
$$
By the prime number theorem there is a fixed $C_R\ge1$ with $q_j\le C_R t$ whenever $j\ge1$. In (6) for group $i\ge1$ now take $y=(C_Rt)^{1/(i+1)}$. Each error $K_i y$ is $O_R(t^{3/4})$. Since adding $j-m_0$ terms to $S_R(m_0)$ costs at most $(j-m_0)\log(C_R t)$, we obtain
$$
 \log P\ge S_R(j)+\log C_0-O_R(t^{3/4}). \tag{7}
$$
The ceiling costs only $O_R(L)$. More generally, multiplying the three choices of $y$ by $t^\eta$ for fixed $0<\eta<1/4$ gives
$$
 \log P\ge S_R(j)+\log C_0+
 \eta L (m_1+m_2+m_3)-O_{R,\eta}(t^{3/4+\eta}). \tag{8}
$$
By (5), $\log T(W)\le jU+O(t^{7/4})$. Equation (7) and $j=O_R(t/L)$ prove (1). The prime-row reduction is exactly the one in the statement of upper.md. The cardinality bound follows from $|\mathcal J_p|\le M(p)+1$.

## 3. The secondary term

Partial summation and the prime number theorem give
$$
 \sum_{i\le n}\log q_i=n\log q_n-\int_2^{q_n}\frac{\pi(y)}y\,dy
 =n(\log n+\log\log n-1+o(1)).
$$
Indeed the integral is asymptotic to $q_n/\log q_n\sim n$. Thus for fixed $R$,
$$
 S_R(j)=j(\log j+\log\log j-1-\log R+o(1)).
$$
Any maximizing $j$ or one coming within $o(t^2/L)$ of the maximum satisfies $j\sim t/(2L)$. To see this, positivity first bounds $j=O_R(t/L)$ and the trial value $\lfloor t/(2L)\rfloor$ excludes $j=o(t/L)$. On this scale the leading quadratic is $(jL/t)(1-jL/t)$ after normalization by $t^2/L$. Its unique maximum forces the assertion. At a maximizing index we therefore have $S_R(j)=j(L-1-\log(2R)+o(1))$. Maximizing the resulting quadratic gives the upper bound in (2), and evaluating at the nearest integer to $t/(2(L-1-\log(2R)))$ gives the matching lower bound.

## 4. Matching envelopes for fixed exponent caps

Fix an integer $d\ge1$ and let $R=d+1$. For each of the two functions
$$
 F(n)=\log|\mathcal B_n|\quad\text{or}\quad
 F(n)=\log\max\mathcal B_n
$$
from [multiplicity.md](../round8/multiplicity.md), one has
$$
 \max_{N/2\le n\le N,\ e(n)\le d} F(n)
 =\Psi_{d+1}(t)+O_d(t^{7/4}). \tag{9}
$$
The upper estimate follows from (1), since $v_q(G_W^H)\le1+\nu_q(n)$ when $D_H(W)=n$. For the lower estimate choose a maximizing index $j$ rounded down to a multiple of $R$. This changes the objective by $O_d(t)$ since only $O_d(1)$ terms of size $O_d(L)$ are removed and $j=O_d(t/L)$.

Take the first $j/R$ primes greater than $\max(7,R)$ and let $P'$ be their product. Use each prime $R$ times in [the construction](../round8/construction.md), giving
$$
 A=(P')^R,\quad D=R(P')^{R-1}D_0,\qquad
 D_0=\sum_{q\mid P',\ q\text{ prime}}(P'/q)(q^2+6q+1)/4 .
$$
Skipping the finitely many small primes changes $\log A$ from $S_R(j)$ by $O_d(L)$. In particular $A=N^{1/2+o(1)}$, all labels are $O_d(t)$ and $D/A=O_d(jt)$. Choose $n=(P')^{R-1}m$ in $[N/2,N]$ with $m$ squarefree and $m\equiv R D_0\pmod {P'}$. This class is reduced, since $4D_0\equiv P'/q\pmod q$ for each prime $q\mid P'$. There are $N/(2A)+O(1)$ candidates. For every prime $l\nmid P'$ the number divisible by $l^2$ in the $m$ variable is at most $N/(2Al^2)+1$. Sum up to $\sqrt{N/(P')^{R-1}}=o(N/A)$ and use $\sum_{l\ge2}l^{-2}<1$ to find a squarefree candidate. This uses $R\ge2$.

Thus $e(n)\le d$ and $n\equiv D\pmod A$. The hypotheses of the counting construction hold since $n/A=N^{1/2+o(1)}$. Its lower bound gives
$$
 \log |\mathcal B_n|\ge j(t-\log A)-O_d(jL)
 \ge\Psi_R(t)-O_d(t).
$$
The maximum is at least the cardinality minus one, giving the same lower estimate for its logarithm. In particular the second term for the squarefree binary cut problem has coefficient $(1+\log4)/4$.

## 5. Quantitative inverse theorem for primes

Suppose now $R=1$ and
$$
 \log T(W)\ge\Psi_1(t)-E,\qquad 0\le E=o(t^2/L).
$$
For every fixed $0<\eta<1/4$ there is a product $A$ of distinct primes, each from a group-zero loss, such that
$$
 H(W)=AC,\quad (A,C)=1,\quad
 \log C\ll_\eta E L/t+t^{3/4+\eta},\qquad
 \log A\sim t/2,\quad \omega(A)\sim t/(2L). \tag{10}
$$
Here $\omega$ counts distinct prime factors. To see this, (5) and (7) first imply that $j$ is within $o(t^2/L)$ in objective value of the maximum. Thus $j\sim t/(2L)$ and $S_1(j)\sim t/2$. Retaining the $V_*$ term in (5) yields
$$
 j(\log P-S_1(j))+m_0(U-V_*)\le E+O(t^{7/4}). \tag{11}
$$
Put $Z_*=E L/t+t^{3/4+\eta}=o(t)$. Since $U\ge V_*$, (8) and (11) give
$$
 \log C_0+L(m_1+m_2+m_3)\ll_\eta Z_*.
$$
In particular $m_0\sim j$, $\log P\sim t/2$, and $\log P-\log A_0\ll_\eta Z_*$ by $\log A_0\ge S_1(m_0)$ and $S_1(j)-S_1(m_0)\ll L(j-m_0)$. By (7) and (11),
$$
 \min(\log(H(W)/P), U/2)=U-V_*\ll E L/t+t^{3/4}.
$$
Since $U\sim t/2$, the logarithmic ratio realizes this minimum.

Remove from $A_0$ the primes chosen at composite loss counts. At each such count the removed least prime is at most the quotient by that prime, so the removed product is at most $C_0$. The remaining product $A$ divides $H(W)$, and $\log(H(W)/A)\ll_\eta Z_*$. Removing $o(t)$ logarithmic mass removes only $o(t/L)$ distinct primes by the estimate for $S_1$ in Section 3. Full-path additivity and $R=1$ prevent any chosen prime at a prime loss count from dividing any other complementary factor of $H(W)$. This proves (10).

For a prime row let $N=p$ and take the reduced $W$ in upper.md, so $D_H(W)$ is either $p$ or $p+H(W)$. For each $q\mid A$ write the associated loss node as $V_q=Y_q v_q$, where $v_q$ is the unique maximum. The local words satisfy
$$
 T(Y_q)>0,\quad H(Y_q)>0,\quad D_H(Y_q)=q,\quad
 |Y_q|<2q,\qquad
 d_q:=D_H(V_q)=q+C_2^H(Y_q).
$$
Indeed the loss condition gives a tortoise child $Y_q$. The hare node has one terminal maximum and is spare, hence precisely one positive child. Its size is bounded by the spare-node estimate. The final formula is the fresh lift identity.

At full nodes $D_H/H$ differs from the sum of the child ratios by an integer, by the local table for $F$. Propagate from $V_q$ to the root. All complementary denominators are coprime to $q$, and therefore
$$
 p\equiv C\sum_{q\mid A,\ q\text{ prime}}(A/q)d_q\pmod A. \tag{12}
$$
In particular $q\nmid d_q$. This is a necessary arithmetic condition at near equality. Compared with the sufficient congruence of construction.md, the differences are the small multiplier $C$ and the possible local residues $d_q$. The proof does not imply that those residues equal the specific quadratic ones used there.

### A necessary condition for matching the secondary term

If $E=o(t^2/L^2)$, the primes dividing $A$ differ from the set of primes through $t/2$ by only $o(t/L)$ elements in symmetric difference. In particular (12) must then hold simultaneously at almost all primes through $(\log p)/2$, with $C=\exp(o(t/L))$. This does not require assuming that the prime upper estimate is attained.

Indeed $Z_*=o(t/L)$, so $j-m_0=o(t/L^2)$ by (8)–(11). Also only $o(t/L^2)$ primes were removed from $A_0$ because their logarithmic mass is $o(t/L)$ and $S_1(\lfloor c t/L^2\rfloor)\sim c t/L$ for each fixed $c>0$. With $n=\omega(A)$, we have $j-n=o(t/L^2)$. Equation (11) and the bound on $\log(H(W)/P)$ now give
$$
 0\le \log A-S_1(n)\le \log H(W)-S_1(j)+S_1(j)-S_1(n)=o(t/L)=o(n).
$$
If at least $\epsilon n$ of the first $n$ primes were missing for some fixed $0<\epsilon<1$, at least $\epsilon n/2-O(1)$ missing primes would have index at most $(1-\epsilon/2)n$. Replacing each of those by a prime above $q_n$ costs at least $-\log(1-\epsilon/2)+o(1)$ in logarithmic mass by the prime number theorem. The other replacements do not decrease the mass. This contradicts the displayed estimate. Finally $n\sim t/(2L)\sim\pi(t/2)$.

## 6. Finite checks

Run `python3 inverse.py` in this directory, with [checks.py](../round8/checks.py) and [tree.py](../round8/tree.py) in the preceding round. The [recorded output](inverse.txt) covers all 16,927 normalized nonempty words of length at most eight with multiplicity at most two and both counts positive. Every integer cutoff from zero to the length is tested. There are 597,688 cumulative lift bounds, 187,984 charge inequalities through the third level, and 7,952 nonempty congruence checks. In these checks the left side of (12) is $D_H(W)$ and we test the extraction whenever $\gcd(H(W),D_H(W))=1$. A separate 36-letter example extracts four simultaneous residues. These finite checks concern the tree and arithmetic identities. They do not verify the asymptotic estimates.
