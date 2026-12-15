# Which longer collisions still need to be counted?

Use natural logarithms and the notation of [shallow.md](shallow.md). After removing a longest common prefix of count $r$, let $X=Y/r$. The target for the number of pairs through count $Y$ is a fixed exponent below $162/125$. The [summable weight](shallow.md#1-a-summable-weight-on-all-histories) allows a uniform budget $X^\sigma Y^{o(1)}$ per prefix, where $\sigma=9/7$.

Here are two additional classes of pairs within that budget.

* One continuation has length four and the other has length at most $\log(X)/40$. In particular this covers four against **any fixed length** for large $X$. A bounded initial range of $X$ for fixed lengths can always be covered by increasing the constant.
* For continuations of arbitrary lengths at least three, take either side. Let $B,D,L$ be the ratios to $r$ of its counts one, two and three operations before the end. The budget holds if
$$
 BD\le X,\qquad B L^{9/2}\le X . \tag{1}
$$

The conditions in the second assertion refer to the **same** chosen side. No coprimality is needed. These assertions use the following general counting argument.

## 1. A bound with separate costs for the last three ancestors

Group $B,D,L$ into dyadic ranges, using the letters henceforth for the respective lower endpoints. By the parent ratio bound, the opposing parent count divided by $r$ is between $B/\sqrt{12}$ and $2\sqrt{12}B$. Let $M$ bound the number of possible opposing parents. Use $P_D,P_L$ for upper bounds on the numbers of admissible prefixes of the chosen continuation at the corresponding ranges $D,L$. These bounds may ignore the rest of the data, including whether a continuation exists.

The number of matched pairs on $(H,N)$ in these ranges is
$$
 \ll Y^{o(1)} M\left(P_D+P_L X/B\right). \tag{2}
$$
Here and below, sums over the constantly many modes and the logarithmically many ranges are absorbed in the subpower term.

To prove (2), fix the opposing parent. If the two parent counts differ, [the divisor test](shallow.md#2-a-divisor-forced-by-the-final-lift) at each of the $P_D$ prefixes gives $Y^{o(1)}$ candidate parent counts whenever its integer is nonzero. The step to each count is determined by its mode, and comparison of the two quartics gives at most four final counts.

If that integer vanishes, fix instead one of the $P_L$ prefixes. As a rational function of the very next ratio, the difference in the divisor test has a nonzero leading term of order twelve, exactly as in [the three-step proof](shallow.md#4-three-against-any-continuation-of-at-least-three-steps). Thus only a bounded number of exceptional ratios can occur. For each, the next shift is $O(X/B)$ since the last ratio is at most $X/B$ and at least half the preceding shift. Again the two final quartics give at most four counts.

In the equal-parent case, fixing one of the $P_L$ prefixes and the opposing parent fixes a two-step output count on our side. The elementary factorization in the same proof gives at most $Y^{o(1)}$ intermediate counts. Each determines the two shifts for fixed modes. There remain $O(X/B)$ final shifts. This proves (2).

Now use $M\ll B^\sigma$, $P_D\ll D^\sigma$, $P_L\ll L^\sigma$. The two terms become $(BD)^\sigma$ and $X B^{\sigma-1}L^\sigma$. Both are at most $X^\sigma$ by (1), since $\sigma/(\sigma-1)=9/2$. Dyadic lower endpoints only decrease the left sides of (1).

## 2. Four steps against a growing number of steps

For four steps, the successive ratios $x_j$ satisfy $x_{j+1}\ge x_j/2$. Thus $B\ll X^{3/4}$ by bounding $x_1x_2x_3\le 2^6x_4^3$ and $B x_4\le X$. Similarly $D\ll B^{2/3}$ and $L\ll B^{1/3}$. One step has $O(L)$ possibilities up to scale $2L$, and two steps have $O(D\log(2D))$ up to $2D$, since the ratios run in unit increments for each fixed input and mode. Hence (2) is
$$
 \ll Y^{o(1)} M (B^{2/3}+X B^{-2/3}).
$$

For an opposing continuation of length at most $\log(X)/40$ take $\delta=1/1000$. On nonempty prefixes of mean $m$ the one-step ratio sum with mark $m^{-1}$ satisfies
$$
 \sum_{\text{children}} x^{-1-\delta}m/m'
 \le 4m\sum_{s\ge0}\frac1{(m+s)(m+s+3)}
 =\frac{4m}3\sum_{j=0}^2\frac1{m+j}<4,
$$
using $x=m+s$, at most two modes and $m'\ge(x+3)/2$. Thus the marked sum through $n$ steps is $O(4^n)$ uniformly. To remove the mark use the same argument as in [shallow.md](shallow.md#1-a-summable-weight-on-all-histories), now with
$$
 \sum_{\text{children}} x^{-1-\delta}(m')^{-\beta}
 \ll_{\delta,\beta}m^{-\beta-\delta}.
$$
Sum over parents of depth at most $n-1$, adding the starting prefix, to deduce the $O(4^n)$ bound with mark exponent $\beta$ from the bound at $\beta+\delta$. A thousand applications suffice. The constants are absolute, although large. For the empty prefix sum over initial counts at exponent $1+\delta$. Consequently
$$
 M\ll B^{1.001} X^{(\log 4)/40}.
$$
Both powers of $B$ in the resulting bound are positive. Using $B\ll X^{3/4}$ gives the exponent
$$
 \frac54+\frac{3}{4000}+\frac{\log 4}{40}<1.2855<9/7 .
$$
Summing over all possible longest common prefixes now costs $O(Y^{9/7+o(1)})$ for both assertions.

## 3. Remaining target

It suffices to count pairs on [the specific surviving subfamily](../round11/sieve.md#5-counting-the-survivors) whose two remainders have length at least four, where neither orientation satisfies (1), and where a four-step remainder faces more than $\log(X)/40$ steps. A sufficient further restriction is to consider only $X>Y^{1/200}$, since for smaller $X$ even counting all pairs costs
$$
 \sum_{r\text{ by prefix},\ X\le Y^{1/200}} O(X^{2\sigma})
 \ll Y^{(201/200)\sigma},\qquad (201/200)\sigma=1809/1400<162/125 .
$$
The sum includes multiplicities and uses the summable weight again. For bounded-letter paths with many steps on both sides, $B,D,L$ can all be near $X$ on the logarithmic scale. Then (2) can still lose nearly a factor $X^\sigma$. The estimate does not give the desired global bound.
