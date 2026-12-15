# Which side can have the larger parent?

Fix any [restricted prefix](../round10/testable.md), possibly empty, of count $r$. Compare two further steps to **any** continuation of at least three steps. Let $rx$ and $rY$ be their respective counts just before the final lift.

**Proposed ordering theorem.** If the final counts and the invariants $N$ agree, then
$$
 Y<x<\sqrt{12}\,Y .
$$
Only the upper bound was available from [round twelve](../round12/local.md#4-restrictions-on-all-longer-competitors). The new strict inequality uses neither the linear residue nor a unit condition. It eliminates an entire ordering and all diagonal pairs. It does not decide the case $x>Y$.

## 1. Moments and ratios

The ratios of the final counts to their parent counts are $m,n$ respectively. Suppose $p=x/Y\le1$ so $n=pm$. Write $Y=yz$, where $z$ is the longer side's penultimate step ratio, and $y$ is the count ratio from the prefix to the input of that step. The letter $z$ in this note always denotes a number. Let $g$ be that input's mean exponent. Use $j,i$ for the modes of the last two steps on the longer side.

We use the following facts about restricted lifts.

* The mean after a step of ratio $h$ from a nonempty parent of variance $v$ and with mode $d$ is $(h+3)/2+(v/2+d)/h$. It lies between $(h+3)/2$ and $h+1/h$ by the [variance bound](../round12/local.md#1-moments). For $d=1$ the old mean is at most $h-1$ and $h\ge7/2$. The bounds also hold initially by direct substitution with $v=0$. Thus $5/2\le g\le y+1/y$ since the last ratio going into $g$ is at most $y$. If $y<5$ there was only one step going into $g$ after the prefix, since the first two ratios are at least $2$ and $5/2$. In that case $g\ge (y+3)/2$.
* For any nonempty parent of mean $\ell+1$, variance $v$ and third centered moment $t$, we have $0\le v\le\ell(\ell-1)$, $0\le t\le\ell(\ell-1)(2\ell-1)$. The upper bounds follow from [log-concavity](../round12/local.md#1-moments). Nonnegative skew follows from the monomial computation in [sign.md, Section 1](sign.md#1-a-tighter-third-moment-inequality), which also works for an initial lift.
* The [output variance](../round11/projection.md#4-a-quartic-test-at-arbitrary-depth) at ratio $h$ is
$$
 (h^2-1)/12+B,\qquad B=k+t/(3h)-k^2/h^2,\qquad k=v/2+d .
$$
For a nonempty input $0\le k\le h^2/2$, and $B\ge0$. For an initial lift this last inequality holds by substitution.

Thus the shorter parent has variance at least $(x^2-1)/12$. Since $m\ge x/2+3/2$, monotonicity of $k-k^2/m^2$ through $m^2/2$ gives a correction at its last step at least $5(x^2-1)/144$. Subtracting $(n^2-1)/12$ from the shorter final variance therefore leaves at least
$$
 \frac{5(p^2Y^2-1)}{144}+\left(\frac1{p^2}-1\right)\frac{n^2}{12}
 \ \ge\ \alpha Y n_0-\frac{n_0^2}{12}-\frac5{144}
 \qquad (0\le n_0\le n), \tag{1}
$$
where $\alpha=10758/100000<\sqrt{5/432}$. Indeed first replace $n$ by $n_0$, using $p\le1$. Then apply arithmetic-geometric mean to the positive terms involving $p^2$ and $1/p^2$. We will show the correction on the longer side is strictly smaller than the left side of (1).

## 2. The continuous range $y\ge7/2$

Let $\ell+1,v,t$ be the mean, variance and third centered moment of the longer parent. Set
$$
 u=1/z,\quad w=g/z,\quad e=\ell/z,\quad N_0=e+(1+i)u,\quad n_0=zN_0.
$$
Thus $n_0\le n$ by the shift restriction. Put $V=v/z^2$, $\kappa=V/2+iu^2$, $\tau=t/z^3$. The longer correction divided by $z^2$ is $\kappa+\tau h/3-\kappa^2h^2$ where $h=z/n\le1/N_0$. We have
$$
 0<u\le2/5,\quad 5u/2\le w\le\min(1-ju,u(y+1/y)),\quad
 1/2\le e\le1 .
$$
The last bound uses the mean estimate at ratio $z$. Write $J$ for half the variance at mean $g$, plus $j$, all divided by $z^2$. The penultimate-step formulas give
$$
 e=(1+u)/2+J,\qquad ju^2\le J\le(w-u)(w-2u)/2+ju^2,
$$
$$
 V\le\min\left(e(e-u),\frac{1-u^2}{12}+J-J^2+
 \frac{(w-u)(w-2u)(2w-3u)}3\right).
$$
The third centered moment is bounded by both [the original estimate](../round12/local.md#1-moments) and [the sharper inequality](sign.md#1-a-tighter-third-moment-inequality), giving
$$
 \tau\le\min\left(e(e-u)(2e-u),\
 e(e-u)(e-2u)/2+\frac{3V^2}{2(e-u)}\right). \tag{2}
$$

For $y\ge22$ a coarse estimate suffices. The scaled correction is at most $1/2+4/25+2/3$ by $\kappa\le1/2+u^2$ and $\tau\le 2e^3$, $h\le1/e$. For a sharper estimate use $t\le v(2\ell-1)$. Indeed $t_*(v)-v(2\ell-1)$ in (1) of [sign.md](sign.md) is convex, zero at $v=\ell(\ell-1)$ and negative at $v=\ell(\ell-1)/3$. Thus $\tau\le2\kappa(2e-u)$ and completing the square bounds the scaled correction by $1/2+4/25+4/9$. This is strictly less than $\alpha yN_0-N_0^2/12-5u^2/144$ for $1/2\le N_0\le9/5$ by evaluating the endpoints at $y=22$.

For $7/2\le y\le22$ the rational interval certificate in [ordering.py](ordering.py) begins at $[7/2,22]\times[0,2/5]\times[1/2,1]$ in $y,u,e$. For each mode pair it does the following.

1. Bound $w$ above using upper $y,u$ in the product and lower $u$ in $1-ju$. Discard boxes violating the lower bound on $w$ or either bound on $e$ implied by $J$. For upper bounds on $J$ use both its formula from $e$ and the displayed inequality. Use lower $u$ in subtractions.
2. To upper bound $J-J^2$, clip the upper bound on $J$ at $1/2$, the global maximum point. Bound $V,\kappa,\tau$ from above by substitution, with lower endpoints in subtractions and lower $e$ and upper $u$ in the denominator of (2). Replace the factor $e-2u$ by its nonnegative part for this estimate. Call the upper bounds on $\kappa,\tau$ respectively $K,T$.
3. Use the lower endpoint $N_-$ of $N_0$ to bound the scaled correction by $K+T/(3N_-)$. If $2K\le N_-^2$ and $K>0$, we can increase $\kappa$ to $K$ by monotonicity and instead use $K+Th/3-K^2h^2$ at $h=\min(1/N_-,T/(6K^2))$.
4. In the right side of (1) divided by $z^2$ use lower $y$, $N_-$ and upper $u$. This is valid since $\alpha yN_0-N_0^2/12$ is increasing through $N_0=9/5$ for $y\ge7/2$. Accept if the resulting lower bound exceeds the preceding upper bound. Otherwise bisect, cycling through the coordinates.

The [output](ordering.txt) gives 875, 337, 195 and 143 leaves respectively for $(j,i)=(0,0),(0,1),(1,0),(1,1)$. Each comparison covers its entire rational box.

## 3. Small ratios and the minimum mean

If $y<7/2$ and the prefix is empty, its next step has ratio two or three. For a nonempty prefix the step has zero shift and mode zero, and the prefix mean is below $7/2$. There are only 22 such prefixes.

Here are details of the finite reduction. Compare positive coefficient sequences in the cut variable by requiring the ratios of the larger to the smaller to be nondecreasing. This order is preserved under dropping the first coefficient and under convolution by the geometric series, the latter because the ratios become successive weighted averages. Multiplying the larger sequence by any series with nonnegative coefficients and positive constant also preserves the comparison when the smaller is log-concave. Indeed for each shift $a$ the ratio $P_{j-a}/Q_j$ is nondecreasing by factoring through $Q_{j-a}$ and using log-concavity of $Q$. All smaller comparison polynomials here are log-concave by [round eleven](../round11/collisions.md#3-a-log-concavity-bound-for-arbitrary-paths). Padding and mode factors have nonnegative series in the cut variable. A lift drops the constant and convolves by the geometric series.

It follows that among paths of a fixed length the least mean is attained by the initial ordinary step of ratio two and then ordinary zero shifts. At length nine this gives $7/2$. These minimum means increase, since the second polynomial has coefficients dominating the first in ratio order (compare $2Z^2+2Z^3+Z^4$ to $Z^2+Z^3$ with $Z=(1-u)^{-1}$, then iterate). Equivalently the extra $Z^4$ has increasing coefficient ratios against both summands. The first three minimum means are $5/2,14/5,3$.

The same order lets the certificate stop increasing a trial shift as soon as the ordinary continuation followed by the remaining zero shifts reaches $7/2$. The initial step starts at two. For later steps the ordinary trial at shift one can be used as a lower bound even though it is inadmissible, since multiplying by $Z$ preserves log-concavity. The [finite recursion](ordering.py) checks lengths one through eight and asserts that every shift loop has reached this stopping criterion.

For the remaining small cases see [the small-ratio proof](small.md). Together the comparisons exclude every ordering with $p\le1$.
