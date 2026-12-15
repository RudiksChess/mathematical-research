# Two raw-moment divisors in the shortest open order-two comparison

**Rudik Rompich · Round seventeen · proof draft for review**

Consider the [restricted histories](../round10/testable.md) without side factors, starting from the empty prefix. The mode of any step may be ordinary or doubled unless specified. Agreement at normalized order two means agreement of the count, mean exponent modulo one and variance, with exponents sampled from the polynomial in $z=(1-u)^{-1}$ in proportion to their coefficients.

**Result.** Compare exactly two letters with exactly three letters. Suppose the **initial letter of the two-step side is ordinary**. Then the number of matched pairs of normalized order two with common count at most $Y$ is
$$
 O(Y^{1/4+o(1)}).
$$
This improves the [earlier half-power estimate](../round13/shallow.md#3-counting-two-against-any-longer-continuation) in this case. In fact there are only $Y^{o(1)}$ possibilities per fixed longer grandparent, even of arbitrary depth, except when that grandparent is the initial ordinary step of size two and its last two modes are ordinary. The exceptional family also satisfies the fourth-root estimate in total. There is no unit restriction.

This is a bound for possible collisions. It does not prove that any collision exists. It leaves open rigidity at order two, including the case where the short side begins with a doubled letter.

## 1. Divisibility forced on the longer parent

Write $b$ for the first count of the short side and $c$ for the longer count just before the final step. Put $a$ for the common output count and $m=a/b$, $n=a/c$. By [parent ordering](../round13/ordering.md), $c<b<\sqrt{12}\,c$. We have $m\ge(b+3)/2$, $b\le\sqrt{2Y}$, $c\ge5$.

The short parent exponent list is $2,\ldots,b+1$. Its variance and third centered moment are $(b^2-1)/12$ and zero. Write $V_B=(b^2-1)/12+2d$ for its variance adjusted by its last mode $d$. Write $V_C=v_C+2i$, $t_C$ for the similarly adjusted variance and ordinary third centered moment of the longer parent, with final mode $i$. For the longer child let $D_C'$ and $S_C'$ be the **sums** of the exponents and of their squares. Then
$$
 2D_C'=c(n^2+3n+V_C),\qquad
 6S_C'=c(2n^3+9n^2+13n+(6n+9)V_C+2t_C). \tag{1}
$$
Indeed a padded exponent $h$ gives the list $2,\ldots,h+1$. For a doubled mode take the signed combination at $h+1,h-1$ minus that at $h$, increasing its variance by two and preserving its third centered moment. Sum the first two powers. On the short side replace $c,n,V_C,t_C$ by $b,m,V_B,0$.

Since $2m$ is integral, each of $2a$, $24 D_B'$ and $24 S_B'$ is divisible by $b$ by substitution. Normalized agreement preserves these divisibilities for $D_C',S_C'$ since the two exponent means differ by an integer and their variances agree. Multiplying the identities (1) by $c,c^2$ respectively gives
$$
 b\mid 12 c^2 V_C,\qquad b\mid 24 c^3 t_C. \tag{2}
$$
Indeed the first follows after multiplying the first identity by $12c$. In the second identity multiplied by $12c^2$ the variance terms become $12(6a+9c)c^2V_C$, and every remaining term except $24c^3t_C$ is divisible by $b$.

## 2. An elimination independent of the longer penultimate shift

Fix the longer grandparent $R$ of count $y$, with mean $g$, variance $v$, third centered moment $t$ and fourth centered moment $w$. It is a nonempty restricted history. Denote the next mode by $j$, and write
$$
 V=v+2j,\qquad W=w+j(12v+2),\qquad r=c/y .
$$
The [moment identities](../round16/skew.md#1-moment-identities) give
$$
 \begin{aligned}
 F(r)&=12r^2 V_C=r^4+(6V-1+24i)r^2+4tr-3V^2,\\
 G(r)&=4r^3 t_C=V(r^2-V)^2+2tr(r^2-V)+(W-V^2)r^2 .
 \end{aligned} \tag{3}
$$
We claim these polynomials have no common complex root except when $R$ has list $2,3$ and $i=j=0$.

For real arguments, use
$$
 G(r)=V(r^2-V+tr/V)^2+(W-V^2-t^2/V)r^2 .
$$
Here $V>0$, $t\ge0$, $v\ge1/4$. For $j=0$ the second coefficient is nonnegative by Cauchy–Schwarz, with equality only on support of size at most two since the centered square must be affine in the centered exponent. The only such input is $2,3$. In fact a later step contributes at least three distinct exponents by lifting the preceding largest exponent, and an initial count at least three gives at least three distinct entries. For $j=1$ the second coefficient is at least $w-v^2-t^2/v+8v-2$, with equality to zero again requiring the same support. On $2,3$ one has $t=0$, and a real common root would require $r^2=V$ and $4V-1+24i=0$, which is exactly the stated exception.

Suppose there is a nonreal common root with real part $\alpha$ and squared modulus $h>0$. Then the common quadratic is $r^2-2\alpha r+h$. The other quadratic for $F$ must be $r^2+2\alpha r-3V^2/h$, and that for $G/V$ must be $r^2+2(\alpha+t/V)r+V^2/h$. Comparing the linear coefficients gives
$$
 \alpha(h+3V^2/h)=2t,\qquad
 \alpha(h-V^2/h)=-t(1+h/V).
$$
For $t>0$ these force $\alpha>0$ and $2(V^2/h-h)=(h+3V^2/h)(1+h/V)$, an impossibility. For $t=0$ the root is purely imaginary. Moreover $t=0$ occurs only at an initial ordinary step. Indeed the initial doubled mode has positive skew by [the initial formula](../round16/skew.md#1-moment-identities), and any step from a nonempty input has positive skew by the same formulas since the input variance is positive and its adjusted variance is strictly less than the squared ratio. For an initial ordinary list $2,\ldots,y+1$, summing powers gives $w=(y^2-1)(3y^2-7)/240\le9v^2/5$. Thus $W<5V^2$ for either $j$, so
$$
 G(i_{\rm im}\sqrt h)=V(h+V)^2-(W-V^2)h>0,\qquad i_{\rm im}^2=-1 .
$$
This finishes the claim.

Now form the integral polynomials $y^4 F(X/y)$ and $6y^6 G(X/y)$. They are integral since the $l$th centered moment has denominator dividing $y^l$. By (2) both values at $X=c$ are divisible by $b$. Their resultant is therefore divisible by $b$, by the integral Bézout identity for the resultant. Outside the exceptional family it is nonzero and depends only on $R,i,j$. All coefficients have size $Y^{O(1)}$ since the largest exponent of $R$ is at most $y+2$ by the top monomial lift, so the same holds for the resultant by its fixed-size determinant. The elementary divisor bound leaves at most $Y^{o(1)}$ choices of $b$, uniformly in $R$.

## 3. Recovering the second parent by a reverse divisor

For each remaining $b$ apply the [final-lift divisor calculation](../round13/shallow.md#2-a-divisor-forced-by-the-final-lift) with the two-step continuation **from $R$**, testing against the fixed short parent of count $b$. The derivation there needs only a fixed opposing parent supplying a quartic. It does not require that this parent arise from $R$. Thus
$$
 c\mid 12 b^2(24y)^{12}(Q_B(a_0)-C_R),
$$
where $a_0=yV/2$ and $C_R\ge-a_0^2/6$ by [the formal remainder bound](../round13/sign.md). The opposing quartic at a variable output count $a$ is
$$
 Q_B(a)=a^4/(12b^2)-a^2/12+a^2 V_B/2-b^2 V_B^2/4 .
$$

To check the sign put $u=(a_0/b)^2$. Since $V\le g^2$ by the [variance bound](../round12/local.md#1-moments) and $b>c\ge yg$, we have $a_0/b<b/(2y)$. Thus $u\le b^2/36$ for $y\ge3$. At $y=2$ one has $a_0\le9/4$ and $b\ge6$, so this remains true. Consequently $u/V_B\le12/35$ and $V_B\ge35/12$. It follows by substitution that
$$
 (Q_B(a_0)+a_0^2/6)/b^2
 =u^2/12+u/12+uV_B/2-V_B^2/4<0 .
$$
The reverse divisor is therefore also nonzero of size $Y^{O(1)}$. It gives only $Y^{o(1)}$ possible $c$. Each $c$ determines the penultimate shift. At fixed $b,c$ the two final variance invariants are quartic polynomials in $a$ with distinct leading coefficients. There are at most four candidate output counts, and the final shifts are then fixed.

For a three-letter opponent, $y$ is its first count and $c\ge y(y+3)/2$. Thus $y\ll Y^{1/4}$, with at most two choices of $R$ at each $y$. This proves the announced estimate outside the exception.

## 4. The exceptional grandparent

Suppose $R$ has list $2,3$ and $i=j=0$. Then $c$ is odd and (3) gives
$$
 V_C=\frac{(c^2-1)(c^2+3)}{48c^2},\qquad
 t_C=\frac{(c^2-1)^2}{32c^3}.
$$
In particular (2) implies
$$
 4b\mid(c^2-1)(c^2+3),\qquad 4b\mid3(c^2-1)^2.
$$
Also $4a\equiv1\pmod c$ by the longer parent's mean formula, so $(b,c)=1$ since $b\mid2a$. These facts force $b\mid c^2-1$. For each odd prime of $b$ other than three the second divisibility requires it to divide $c^2-1$, and the first then gives the full prime power. For three use $3\nmid c$ when $3\mid b$. At two use $\nu_2(c^2+3)=2$.

Put $k=(c^2-1)/b$ and $p=b/c$. Since $4a=b(4m)\equiv1\pmod c$ and $bk\equiv-1\pmod c$, there is an integer $L$ with
$$
 4m=Lc-k,\qquad
 u=m/c=(L-1/p+1/(pc^2))/4,\qquad n=pm .
$$
In particular $L>2p+1/p\ge3$ by $m\ge(b+3)/2$. Subtract the two output variances and multiply by $12/c^2$. Using the [lift formula](../round16/skew.md#1-moment-identities) gives
$$
 0=(p^2-1)u^2-p^2/2+1/8+
 \frac1{u^2}\left(\frac{p^4}{48}-\frac1{768p^2}\right)+O(c^{-2}) . \tag{4}
$$
Indeed $V_B/c^2=p^2/12+O(c^{-2})$, $V_C/c^2=1/48+O(c^{-2})$, $t_C=O(c)$ and $t_B=0$. The error is uniform since $1<p<\sqrt{12}$ and $u\ge1/2$. In particular $(p^2-1)u^2=O(1)$, so $L\ll\sqrt c$ by $p\ge1+1/c$.

Replace $u$ on the right of (4) by $u_0=(L-1/p)/4$ and denote the expression without the error by $J_L(p)$. Then
$$
 |J_L(p)|\ll L/c^2,\qquad J_L'(p)\gg L^2
 \quad(1<p<\sqrt{12},\ L\ge4)
$$
where the first estimate is at a match. For the second, the derivative of the first two terms is at least $p((L-1)^2/8-1)\ge p L^2/128$. The fraction term is increasing since both $p^4/(L-1/p)^2$ and $-1/(p^2(L-1/p)^2)$ increase there.

On a dyadic interval $C\le c<2C$ and for fixed $L$, all candidate $p$ lie within $O(C^{-2})$ of one another. Since $(b,c)=1$, distinct pairs give different fractions spaced at least $1/(4C^2)$ apart. This leaves $O(1)$ pairs per $L$ and $O(\sqrt C)$ per interval. There are again at most four choices of $a$ per pair by comparing quartics. Summing the geometric bound through $c\le\sqrt{2Y}$ gives $O(Y^{1/4})$ in the exceptional family.

### Scope

For a doubled initial short letter, the congruence $2a\equiv2\pmod b$ replaces $b\mid 2a$. The normalized derivative alignment is then visible modulo $b$. The two separate divisibilities (2) no longer follow, so the above elimination does not establish the same estimate in that case.

## 5. Finite checks

For an explicit finite cutoff, the variance equation before expansion gives
$$
 (p^2-1)m^2\le6V_B+3V_C^2/n^2\le7c^2
$$
using $b^2<12c^2$, $n\ge c/2$, $V_C\le c^2/24$ and $c\ge5$. Consequently $u^2\le7c/2$ and $L\le9\sqrt c$. The [test program](rigid.py) checks all candidates in the exceptional family through $c=500$ by enumerating $b\mid c^2-1$, then $L$, reconstructing both shifts and testing the exact variance. The [recorded output](rigid.txt) has no equality among 132,729 admissible shift and mode choices. It also verifies the short-side divisibilities, tests 192 resultants including the expected zero and checks both integer-polynomial evaluations against the direct exponent lists. Run `python3 -B rigid.py` in this directory.

## 6. Reversing the initial congruence for a doubled start

There is a further restriction in the remaining two-against-three problem. Suppose the two-step side starts doubled with count $b$ and has final mode $d$. Suppose the three-step side starts **ordinary** with count $y$, with no conditions on either later mode. Then
$$
 \begin{cases}
 y/\gcd(y,960)\mid b^2-1 & (d=0),\\
 y\mid 2^5 3^4 & (d=1).
 \end{cases} \tag{5}
$$
In particular in the second case the initial count of the longer side has at most 29 possibilities, independently of the output size.

Indeed $[u^i]P_y=\binom{y+i+1}{i+1}-1$ for the initial ordinary list. Multiplication by $(i+1)!$ makes this divisible by $y$ by setting $y=0$ in the resulting integral polynomial. A lift has integral Taylor coefficients and uses input coefficients through order $i+1$ to find output order $i$, by the defining formula. Two lifts therefore give
$$
 y\mid 6a,\qquad y\mid 24 D'_C,\qquad y\mid120 S'_C,
$$
since the sum of squares is twice the second cut coefficient minus the first. Again these divisibilities pass through the integer translation to the shorter output.

Now $V_B=(b^2+11+24d)/12-1/b^2$ and $t_B=(b^2-1)(b^2-4)/(2b^3)$ by (1) of [the skew calculation](../round16/skew.md#1-moment-identities). Multiplying the first identity in (1) of this note for the short side by $12b$ gives
$$
 y\mid 12 b^2 V_B=b^4+(11+24d)b^2-12 .
$$
Multiplying the second identity by $60b^2$ then gives
$$
 y\mid 120 b^3 t_B=60(b^2-1)(b^2-4).
$$
For $x=b^2$ and $d=0$ the first polynomial is $(x-1)(x+12)$. Since $\gcd(x+12,60(x-4))$ divides $960$, the first assertion follows.

For $d=1$ put $F=x^2+35x-12$. We have $F(1)=24,F(4)=144$ when $F$ is viewed as a polynomial in $x$. Thus no prime above five can divide both integers, and five is excluded by $x^2-2\not\equiv0\pmod5$.

* At two, if $4\mid b$ then $F$ has valuation two. If $b\equiv2\pmod4$, then $x\equiv4\pmod{32}$ and $F$ has valuation four. For odd $b$, either $16\mid x-1$ giving valuation three in $F$, or $x-1$ has valuation three giving valuation five in $60(x-1)(x-4)$.
* At three, if $3\mid b$ the valuation of $F$ is one. Otherwise write $x=1+3t$. Divisibility of $24+111t+9t^2$ by nine requires $t\equiv1\pmod3$. Thus $x\equiv4\pmod9$. If $27\mid x-4$ then $F$ has valuation two. Otherwise $60(x-1)(x-4)$ has valuation four.

This proves (5). The reverse argument uses the initial ordinary list on the longer side. It does not give either restriction when both lists start doubled.
