# A sharp cost bound for one projection schedule

**Rudik Rompich · Round sixteen · proof draft**

The denominator in [the logarithmic estimate](logarithm.md) is unavoidable for the following **budget rules**. These rules are sufficient conditions used by that proof. No lower bound on the true cost of projecting records is claimed.

## 1. The schedule

Consider any stage from order $k$ to $2\le q<k$. Write $d$ for the number of lifts and $K=q+d\ge k$. Suppose the lifts are grouped into consecutive blocks of length at most $q$, with log shift scales $w_j$ constant on block $j$, and satisfy
$$
 K w_1\ge L,\qquad w_{j+1}\ge (1+16/q)w_j.
$$
The first inequality is the scale charge in [separation.md](separation.md), even if the reciprocal-distance overhead were free. The second is weaker than the gap from [position recovery](robust.md). Allow arbitrarily many blocks and any padding. Let $L'$ budget the new log count by adding at least the sum of the log scales of the lifts to the starting log count budget $L>0$.

Then
$$
 \frac{L'}L\ge \frac{2+\log k}{2+\log q}. \tag{1}
$$
Indeed write $t=d/q$ and $x_+=\max(x,0)$. The lift at zero-based position $i$ is in a block numbered at least $1+\lfloor i/q\rfloor$. The average of $\lfloor i/q\rfloor$ over $0\le i<d$ is at least $(t-1)_+/2$. To check this, write $d=mq+r$, $0\le r<q$. The sum is $qm(m-1)/2+mr$, exceeding $d(t-1)/2$ by $r(1-r/q)/2$. Thus Bernoulli's inequality gives
$$
 \frac{L'}{L}\ge 1+\frac{t}{1+t}\left(1+\frac{8(t-1)_+}{q}\right).
$$
Now
$$
 \frac{1+t}t\log(1+t)
 \le 1+\log(1+t)
 \le 1+\log q+\frac{(t-1)_+}q
 \le (2+\log q)\left(1+\frac{8(t-1)_+}q\right),
$$
using $q\ge2$ in the middle inequality. Since $k/q\le1+t$, this proves (1).

Across arbitrary stages ending at bounded order, the estimates telescope to $L_{\rm end}/L_{\rm start}\gg\log k_0$. This matches [the upper bound](logarithm.md#2-iteration) for $k_0=C_0\log^* U$, including the dependence on $k_0$. Improving only the reciprocal-distance term, changing block lengths or removing the cap on the number of blocks cannot improve the order of this bound while retaining both scale charges.

## 2. A test that would bypass both charges

Here is a different sufficient condition, with no shift reconstruction hypothesis. Use the order-$k$ family at log mass $U$ [just before the top lift](logarithm.md#1-stopping-the-initial-construction-just-before-the-lift), $k=C_0\log^*U$. Keep a dyadic interval $B<H\le2B$ of mass at least $\exp(U-o(U))$. This is possible since $\log H=O(U)$. Write $N$ for the number of retained representatives, so
$$
 N\ge B\exp(U-o(U)).
$$
They have degree at most $\exp(O((\log U)^4))$. Set $J=\lfloor\exp(\sqrt U)\rfloor$, $d=k-2$. Choose independent uniform integers $c_1,\ldots,c_d$ in $[J,2J]$. Test the $d$ ordinary lifts of shifts
$$
 s_i=c_i+t,\qquad 1\le t\le J.
$$
Append two **formal test lifts** of shifts $t+J$. These last two serve only to describe agreement through order two. Write $H_i(P;t)$ for the count after $i$ steps from input $P$.

For a given offset vector $c$, let $A(c)$ be the number of ordered pairs of distinct representatives $P,Q$ for which the three polynomials
$$
 H_i(P;t)-H_i(Q;t),\qquad i=d,d+1,d+2
 \tag{2}
$$
have a common integer root in $[1,J]$. A sufficient condition for $V(y)\ge y^\delta$ for some fixed $\delta>0$ and all sufficiently large $y$ is
$$
 \mathbb E_c A(c)\le N\exp(U/2) \tag{3}
$$
for the above choices at every sufficiently large $U$. The constant $1/2$ can be replaced by any fixed number below one. Condition (3) remains open.

### Why these polynomials suffice

Use $u=1-1/z$. The ordinary lift acts by
$$
 P_+=z(z^s P-P(1))/u .
$$
The first three coefficients at time $d$ give the three test counts by a triangular linear transformation with diagonal entries one, since each lift shifts the next coefficient down with multiplier one. Thus the common-root condition is exactly equality of the three **unnormalized** coefficients for that parameter.

Each count at time $i$ is a polynomial of degree at most $i$ in $t$, since $[u^h]z^{t+c}$ is polynomial of degree $h$ with leading coefficient $1/h!$. More precisely, if $m$ is the first nonzero coefficient of $P-Q$ at $u=0$, for each $i\ge m$ the count difference has degree exactly $i-m$. To see this, start with $u^m$. A coefficient of index $l$ can move to $l+h-1\ge0$ with a polynomial multiplier of degree $h$ with positive leading coefficient, for every $h\ge0$. This follows by expanding $z^{s+1}$, with the subtraction at index $l=0$ replacing $(z^{s+1})$ by $(z^{s+1}-z)$ there, where $h\ge1$. For a path ending at index zero the sum of these degrees is $i-m$. One such path decreases the index to zero then stays there. Higher initial coefficients give lower degrees. The representatives are distinct at normalized order $k$, hence $m\le k$ and the last polynomial in (2) is nonzero. In particular there are at most $k$ possible integer roots per pair. This degree estimate alone is much weaker than (3).

### Conditional deduction

Average over $c$ and an independent uniform $t$ in $[1,J]$. Given $t$, each shift through step $d$ is independently uniform on an interval of length $J$ up to rounding. Every degree and count ratio is at most $5kJ$ for large $U$. Thus $\log H=O(U)$ throughout. As in [the elementary sieve](../round15/terminal.md#3-retaining-reciprocal-mass), at a unit input avoid one residue per prime of twice the positive variance invariant outside the input count. Its logarithm is $O(U)$, and $\log J\gg(\log U)^2$. At least a fraction $\gg U^{-2}$ of the choices give a unit output at each step. All earlier unit and nonmonomial hypotheses hold inductively. The expected number $G$ of inputs passing all $d$ steps is therefore $\ge N\exp(-o(U))$.

For a fixed draw, let $T$ be the number of distinct unnormalized triples among these $G$ survivors and $D_2$ their number of ordered equal-triple pairs, including the diagonal. Then $G^2\le T D_2$. By (3),
$$
 \mathbb E D_2\le N+\mathbb E A(c)\le N(1+e^{U/2}).
$$
Cauchy's inequality gives $\mathbb E T\ge(\mathbb E G)^2/\mathbb E D_2\ge N\exp(-U/2-o(U))$. Choose one draw attaining this lower bound. Each normalized order-two class has at most $5kJ+1$ different exact triples because an aligning power of $z$ shifts the mean exponent by an integer, and all means lie between zero and $5kJ$. Counts are at most $2B(5kJ)^d$. Hence the resulting unit order-two mass is at least
$$
 \frac{N\exp(-U/2-o(U))}{(5kJ+1)\,2B(5kJ)^d}\ge \exp(U/2-o(U)).
$$
The [final determinant projection](../round15/products.md#4-projecting-the-remaining-coefficients) with target log mass $U/3$ and log count and degree budget $C U$ for fixed sufficiently large $C$ now gives the asserted fixed-power supply, choosing $U=(\log y)/(4C)$. It uses the fresh maximum from the actual final lift. The two test lifts are never applied to the representatives used in this projection.

This alternative trades the lower bound on the shift scale for a common-root count on a given finite family. Merely ruling out identical polynomial triples or using the degree bound in $t$ does not supply the exponential saving required by (3).

## 3. Finite checks

Run [barrier.py](barrier.py) with Python 3 to reproduce [barrier.txt](barrier.txt). The schedule checks use floating point and the smallest scales allowed by the rules. The polynomial checks use exact arithmetic through order eleven, including signed inputs constructed to force common roots. They test the algebra, without estimating (3) on the product family.

An independent implementation in [roots.py](roots.py) tests the degree assertion by repeated integer differences, checks equivalence with the three consecutive counts and constructs signed inputs with prescribed roots by reversing the lift. It also tests a small family of products of two standard prime labels. The [output](roots.txt) gives finite checks of the formulas. The signed examples serve as positive controls and need not be differences of legal words. None of these examples verifies (3) at growing scales.
