# Collisions after a short continuation

Use the [restricted histories](../round10/testable.md), counting the initial operation, and
$$
 G=H+Du+Eu^2+\cdots,\qquad N=2HE-D(D+H).
$$
Do not impose coprimality. We compare distinct histories at the same count $a\le Y$. For normalized triples we require equality of $(a,D\bmod a,N)$. Most estimates below need only $(a,N)$.

**Results.**

* A history of depth two can match one of depth three on $(a,N)$ in at most $Y^{1/2+o(1)}$ pairs. Against **all** deeper histories the bound is $Y^{9/14+o(1)}$.
* After any specified shared prefix of count $r$, comparing two further steps against three or more, the corresponding bounds are $(Y/r)^{1/2}Y^{o(1)}$ and $(Y/r)^{9/14}Y^{o(1)}$. All bounds are uniform in the prefix. The empty prefix has count one.
* Among pairs with equal normalized triples, remove their longest common prefix and consider the shorter remaining length. The total number with this length at most **three** is $O(Y^{9/7+o(1)})$. This exponent is below $162/125$, the [threshold sufficient for the typical-row problem](../round11/README.md#what-the-larger-experiment-says).

These are upper bounds on numbers of pairs. They do not prove that two steps and three steps never coincide. They leave the pairs with at least four remaining steps on each side untreated.

## 1. A summable weight on all histories

Set $\sigma=9/7$. For any prefix of count $r$, sum over all its finite continuations, with $c$ the count of each endpoint. Then
$$
 \sum (c/r)^{-\sigma}\ll 1. \tag{1}
$$
The implied constant is absolute. Histories have multiplicity in this sum, even if some of their statistics coincide.

For a nonempty prefix let $m$ be the mean exponent of its polynomial in $z=(1-u)^{-1}$. We have $m\ge 5/2$ and the variance $v$ satisfies
$$
 v\ge (m-2)(m-1)/3.
$$
Indeed each monomial of exponent $j$ after padding contributes the uniform list $2,\ldots,j+1$ or that list with the last term increased by one. In the first case equality holds for this list. The second case increases the left side by $1-1/j^2$ and the right by $1/3+1/(3j^2)$, with $j\ge3$. Average using convexity and the nonnegative variance of the conditional means. An ordinary or doubled step with shift $s$ increases the count by a factor $x=m+s$. Its new mean satisfies
$$
 m'=x/2+3/2+(v/2+d)/x\ge (x+3)/2+(m-2)(m-1)/(6x),
$$
by the [one-step identity](../round12/local.md#1-moments), with $d=0,1$ the mode.

With mark $m^{-2}$, the one-generation weight ratio is therefore at most
$$
 \sum_{s\ge0}(1+\mathbf1_{s\ge2})x^{-9/7}
 \left(\frac{2mx}{x^2+3x+(m-2)(m-1)/3}\right)^2<.999. \tag{2}
$$
Here $s=0,1$ each has one allowed mode. For $m\ge128$ drop the positive corrections in the denominator and bound the tail after $s=0$ by an integral. This gives $m^{-9/7}(4+7m/2)\le452/512$.

On $[5/2,128]$ inequality (2) is an integer certificate in [path_mass.py](path_mass.py). On each interval $[p/512,q/512]$ with $q=p+\lfloor p/250\rfloor$, use the upper endpoint in the numerator $2m$ and the lower endpoint in $x$ and $(m-2)(m-1)$. This is valid because $x+3+(m-2)(m-1)/(3x)$ increases for $x\ge m$ when the correction is fixed. Sum through $s_0=\lfloor10p/512\rfloor+30$, then use the same integral bound on the remainder, namely
$$
 \frac72(q/512)^2(p/512+s_0)^{-16/7}.
$$
The script bounds powers with exponent $-9/7$ from above by seventh-power integer comparisons, then rounds upwards. All 1,011 intervals pass, with upper bound below $.990$ in the [output](path_mass.txt).

Consequently the sum in (1) with each term multiplied by its endpoint mark is bounded uniformly by geometric summation. To remove the mark, for any fixed $\beta\ge0$ observe
$$
 \sum_{\rm children} x^{-\sigma}(m')^{-\beta}
 \ll_\beta m^{-(\beta+2/7)}.
$$
Indeed $m'\ge x/2$ and an integral bounds the sum of powers. If the sum over all endpoints with exponent $\beta+2/7$ on the mark is uniformly bounded, sum this inequality over the parents to obtain the bound for $\beta$, adding the initial endpoint. Seven applications give (1). For the empty prefix, sum the initial counts $k^{-\sigma}$ over the two possible modes and apply the nonempty case.

## 2. A divisor forced by the final lift

Write $L(f)=z^2(f(z)-f(1))/(z-1)$ and $K=z-1+z^{-1}$. A step sends $P$ to $L(z^sK^dP)$. A final step of mode $i$ on a parent
$$
 P_1=b+Du+Eu^2+Fu^3+\cdots
$$
gives an output with
$$
 N'\equiv 2DF-DE-E^2+2iD^2\pmod b. \tag{3}
$$
In fact the final count is $a=D+bs$ and modulo $b$ the next coefficients are
$$
 D'\equiv D+E+sD,\qquad
 E'\equiv D+E+F+s(D+E)+\binom{s+1}2D+iD.
$$
Substituting into $2aE'-D'(D'+a)$ cancels all occurrences of $s$. These congruences are integral, including when $b$ is even.

Fix the common prefix $P$, and consider the side with exactly two further steps. Use count $r$, mean $\mu$, and centered moments $2k,6T,24W$ of orders two through four for $P$. For the empty prefix use $P=1$, $r=1$ and zero moments. With first mode $d$ and penultimate count $b$ the first shift is $b/r-\mu$. Consequently $D,E,F$ of its output are rational polynomials in $b$. To see this, expand $z^{b/r-\mu}K^d P$ through degree four in $u$ and apply $L$, which drops the first term, lowers powers and multiplies by $z$. A common denominator divides $24r^4$ by the binomial expansion, since $r\mu$ is integral.

Put $\eta=k+d$. At the formal value $b=0$, the first shift centers the exponents at zero. The coefficients are
$$
 D_0=r\eta,\quad E_0=r(2\eta+T),\quad
 F_0=r(35\eta/12+5T/2+W+d/12+dk).
$$
Indeed the normalized input before applying $L$ has linear coefficient zero and coefficients $\eta,\eta+T,11\eta/12+3T/2+W+d/12+dk$ in degrees two through four. The right side of (3) evaluated at zero is therefore
$$
 C=r^2\big((2i-1/6)\eta^2-T^2+2\eta(W+d/12+dk)\big). \tag{4}
$$

Fix the longer side up to its last lift and choose its final mode $j$. Write $c$ for its parent count, $v,t$ for the parent exponent variance and third centered moment, and $R=v/2+j$. By [the quartic formula](../round11/projection.md#4-a-quartic-test-at-arbitrary-depth), its invariant at final count $a$ is
$$
 Q(a)=a^4/(12c^2)-a^2/12+a^2 R+ac t/3-c^2 R^2.
$$
The coefficients have common denominator dividing $12c^2$, since $c^2v$ and $c^3t$ are integers. In a match, $a\equiv D\bmod b$, so (3) implies
$$
 b\ \mid\ 12c^2(24r)^{12}\big(Q(D_0)-C\big). \tag{5}
$$
For clarity, first multiply the congruence by the displayed denominator. This clears coefficients of the polynomials $Q(D)$ and $2DF-DE-E^2+2iD^2$ in $b$: even the fourth power of $D$ costs at most $(24r^4)^2$ because $D$ uses only the input through degree two, with denominator dividing $2r^2$. Then set $b=0$ in the remaining polynomials modulo $b$. This procedure requires no inversions modulo $b$.

For a nonempty common prefix, the [sign estimate](sign.md) proves $Q(D_0)<-D_0^2/6\le C$. For the empty prefix we have $D_0=d$, $C=2id$. The opposite parent, being at least two steps deep, has $c\ge5$ and $v\ge7/16$ by [the lower variance estimate](../round12/rigidity.md#4-recovering-the-parent-count-at-arbitrary-depth) with last ratio at least $5/2$. In particular $Q(0)<0$. Also $Q(1)<0$. For $c\ge6$, $|t|\le v\sqrt{cv}$ since each centered exponent has square at most $cv$. The positive terms $R+c|t|/3$ divided by $c^2 R^2$ are at most
$$
 \frac{2}{c^2v}+\frac{4}{3\sqrt{cv}}<1 .
$$
At $c=5$ the only possible parent has exponents $2,2,3,3,4$ and the inequality $Q(1)<0$ follows directly for both modes. Thus (5) always has nonzero right side.

The integer in (5) is $Y^{O(1)}$ in absolute value. All counts are at most $Y$ and all exponent lists have maximum at most count plus two, by their highest input monomial. All constants are absolute. The elementary divisor bound gives $Y^{o(1)}$ possible $b$ uniformly for the fixed prefix, opposing parent and modes.

## 3. Counting two against any longer continuation

Put $X=Y/r$. By the [equal-count case of the ordering estimate](ordering.md), if the longer continuation has at least three steps, $c=b$ is impossible at a match. Also $c<\sqrt{12}\, b$ by [the general ratio bound](../round12/local.md#4-restrictions-on-all-longer-competitors). By the quartic identity, for given parents and final modes at most four possible $a$ can match, since the leading coefficients differ. The shifts are then determined. Equation (5) thus costs only $Y^{o(1)}$ matched pairs per longer parent.

The short first count ratio $b/r$ is followed by a ratio at least $b/(2r)$ by the mean identity. Thus $b\le r\sqrt{2X}$ and $c\ll r\sqrt X$. By (1) there are $O(X^{9/14})$ possible longer parents. If the longer continuation has exactly three steps, its parent uses just two further steps, so there are only $O(\sqrt X\log(2X))$ choices. Indeed the first ratio $x$ runs in increments of one from a value at least two, and its successor has $O(\sqrt X/x)$ choices. This proves both fixed-prefix estimates including the empty prefix.

## 4. Three against any continuation of at least three steps

We describe a separate uniform estimate without a sign condition at the formal value. For a fixed common prefix of count $r$ and $X=Y/r$ the number of matches with both continuations of length at least three and at least one of length exactly three is at most
$$
 X^{25/21}Y^{o(1)}. \tag{6}
$$
We require only equal $(a,N)$.

Let $b,c$ be the penultimate counts with $b$ on the three-step side. By [the general ratio bound](../round12/local.md#4-restrictions-on-all-longer-competitors), $b/c$ and $c/b$ are less than $\sqrt{12}$. The three ratios on the short side satisfy $x_2\ge x_1/2$, $x_3\ge x_2/2$. Since $x_1x_2x_3\le X$, this gives $b/r=x_1x_2\ll X^{2/3}$. Group $c/r$ into dyadic intervals $[B,2B)$, so $b/r\asymp B$ and $B\ll X^{2/3}$. By (1) there are $O(B^{9/7})$ opposing parents per interval.

**Equal parent counts.** For each such parent, there are only $Y^{o(1)}$ choices of a two-step short parent of count $b=c$ above the common prefix. Indeed with first shift $s_1$, first mode $d$ and second shift $s_2$, let $x=\mu+s_1$. Then
$$
 b/r=x(x/2+3/2+s_2)+k+d.
$$
Thus the positive integer $rx$ divides the positive integer $2rb-2r^2(k+d)$, of polynomial size in $Y$. It determines $s_1$ and then $s_2$ for each mode choice. There are $O(X/B)$ possibilities for the last shift, after which the matching shift on the other side is fixed. The resulting bound $O(XB^{9/7-1})Y^{o(1)}$ is at most $X^{25/21}Y^{o(1)}$.

**Unequal parent counts.** Fix an opposing parent, hence $c$, and all modes. Write $x$ for the first ratio on the three-step side. Since $x_1x_2\asymp B$ and $x_2\ge x_1/2$, there are $O(\sqrt B)$ choices of $x$. Apply (5) using the state after this first step as the new prefix. It has count $r'=rx$. The opposing parent need not extend this new prefix. The divisibility itself did not use that property.

To apply this argument it suffices to check that only a bounded number of $x$ can make the right side of (5) vanish. With the initial prefix and all modes fixed, the new mean and centered moments $2k',6T',24W'$ are rational functions of $x$ of bounded degrees. Indeed each original exponent, shifted by $x-\mu$, contributes a list from two to that shifted exponent plus one, possibly raising the highest entry by one. The sum of powers of order $h$ is a polynomial of degree $h+1$ with leading coefficient $1/(h+1)$ in the shifted exponent, by summation of powers. The same computation applies to an empty initial prefix. After summing over the original $r$ exponents and dividing by $rx$, the normalized raw moments have leading terms $x^h/(h+1)$. In particular
$$
 k'\sim x^2/24,\qquad T'=O(x^3),\qquad W'=O(x^4)
$$
as $x\to\infty$ with the original data fixed. Put $\eta'=k'+d$, using the second mode $d$. Then $D'_0=rx\eta'\sim rx^3/24$, so the rational function $Q(D'_0)$ grows as a positive constant times $x^{12}$ while (4) for the new prefix is $O(x^8)$. Their difference is not identically zero. Clearing the powers of $x$ in the denominators leaves a polynomial of absolutely bounded degree. This proves the exceptional-set claim uniformly, without any uniformity requirement on the asymptotic comparisons.

At every nonexceptional $x$ there are only $Y^{o(1)}$ possibilities for $b$ by (5). The shift attaining $b$ is determined, then at most four $a$ can match since $b\ne c$. At each exceptional $x$ there are $O(X/B)$ possible second shifts $s$, since the mean following the second step is at least $s/2$ and $a\ge bs/2$. Again each $b$ gives at most four matches. Combining both cases, including the preceding equal-parent estimate, yields
$$
 Y^{o(1)}\max_{1\le B\ll X^{2/3}}
 B^{9/7}\left(B^{1/2}+X/B\right)
 \ll X^{25/21}Y^{o(1)}.
$$
This proves (6). There is no need for a uniform integral-point estimate on a family of algebraic curves.

## 5. Summing over prefixes

For equal normalized triples, the [local rigidity theorem](../round12/local.md) excludes shorter remainders of length one, or two on both sides. A strict extension always raises the count. Thus the remaining cases with shorter length at most three are covered by Sections 3 and 4. Both fixed-prefix exponents are below $9/7$. Summing over all possible longest common prefixes uses
$$
 \sum_{P:\ r\le Y}(Y/r)^{9/7}\ll Y^{9/7}
$$
by (1), including the empty prefix. This gives the third assertion.

## Checks

Run [shallow.py](shallow.py) and [path_mass.py](path_mass.py) using Python 3.9 or newer. The first performs 528 formal evaluations and congruence checks, then compares the 119,596 depth-two paths through count 8,192 against all 551,806 deeper histories there. No pair agreed even on $(H,N)$. See [shallow.txt](shallow.txt) and [path_mass.txt](path_mass.txt). The finite comparison does not exclude a first collision above this range.
