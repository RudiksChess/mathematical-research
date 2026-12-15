# The third centered moment separates two steps from every greater depth

**Rudik Rompich · proof draft for review**

For [restricted histories](../round10/testable.md) starting at the empty prefix, compare a path of exactly two letters with one of at least three. If their counts and variances agree, then the **short path has strictly larger third centered moment**. In particular a normalized record of order three from a two-step path identifies that path among all restricted histories. There is no coprimality condition.

This deals with the shortest unresolved case for normalized order two by using one extra coefficient. Whether the extra coefficient is necessary remains open. The proof uses the [parent ordering theorem](../round13/ordering.md) and a finite check.

## 1. Moment identities

Begin at $P=1$, write $z=(1-u)^{-1}$ and use
$$
 P_+=z^2(z^s K^e P-P(1))/(z-1),\qquad K=z-1+z^{-1}.
$$
The first shift satisfies $s\ge2+e$ with $e=0,1$. Later an ordinary shift is zero or at least two and a doubled shift is positive. Each exponent $j$ contributes the list $2,\ldots,j+s+1$ with its last term increased by $e$. With multiplicities, the exponent list has size $H=P(1)$. Write $\mu,v,t,w$ for the mean and second, third and fourth centered moments of a uniformly chosen entry. Here $N=H^2v$ in the notation of the [local rigidity result](../round12/local.md). Agreement through order three at $u=0$ after multiplying by an integer power of $z$ implies agreement of $H,v,t$. Indeed substitution $z=\exp(\xi)$ gives the ordinary moment generating function up to mass and translation.

For a step put
$$
 r=\mu+s,\quad V=v+2e,\quad W=w+e(12v+2),\quad B=r-V/r .
$$
Then
$$
 H_+=rH,\quad \mu_+=(r+3)/2+V/(2r),\quad
 v_+=(r^2-1)/12+V/2+t/(3r)-V^2/(4r^2),
$$
$$
 4r t_+= B^2V+2Bt+W-V^2. \tag{1}
$$
To verify these equations, sample the padded exponent $a$ from $z^sK^e P/H$ with signed weights. The factor $K$ replaces a point by its two neighbors minus itself. Thus $a$ has mean $r$ and centered moments $V,t,W$. The list $2,\ldots,a+1$ has mean $(a+3)/2$, variance $(a^2-1)/12$ and third centered moment zero. Weight the lists by $a/r$ relative to the signed measure. Writing $M=\mathbb E[a^2]/r$, this gives the stated mean, variance and
$$
 8r t_+=\mathbb E[a((a-M)^3+(a^2-1)(a-M))]
 =2\mathbb E[a^2(a-M)^2],
$$
where $\mathbb E[a(a-M)]=0$. Expansion about $r$ gives (1).

For every nonempty input the [variance bound](../round12/local.md#1-moments) gives $v\le(\mu-1)(\mu-2)$, so $V\le r^2$. Throughout, $v\ge1/4$ and $t\ge0$ after the initial operation. Initially
$$
 v_+=(r^2-1)/12+e(1-r^{-2})
$$
and $4rt_+$ is zero in ordinary mode or $2(r-2/r)^2-2$ with $r\ge3$ in doubled mode. Subsequently $W-V^2=w-v^2+e(8v-2)\ge0$. Since $B\ge0$ and $r\ge5/2$, induction in (1) proves both bounds. In particular the variance correction to $(r^2-1)/12$ is always nonnegative.

## 2. Different penultimate counts

Write $x,c$ for the parent counts of the shorter and longer paths, and $m,n$ for their final ratios. Assume equal final counts and variances. By [parent ordering](../round13/ordering.md), $x>c$ and $n=(x/c)m$. Here $c\ge5$, $x\ge6$ and $m\ge(x+3)/2$. Denote the shorter and longer output third moments by $t_S,t_L$.

On the short side $(x^2-1)/12\le V\le x^2/12+3\le m^2/3$ at the final lift, so (1) gives
$$
 4t_S/m\ge(1-V/m^2)^2V\ge(x^2-1)/27. \tag{2}
$$
Let $Q$ denote the longer parent and use $v,t,w$ for its moments. As $n\ge(c+4)/2$, (1) gives
$$
 4t_L/n\le v+2+\frac{4t}{c+4}+\frac{4(w+12v+2)}{(c+4)^2}=:A(Q). \tag{3}
$$
We prove $A(Q)<c^2/27$ for $c\ge26$. This suffices since $4t_L/m<xc/27\le(x^2-1)/27$ by integrality. The smaller cases will also be covered.

## 3. The bound for $c\ge200$

Let $R$ produce $Q$ by a lift of shift $s$, ratio $r=c/y$, where $y=R(1)\ge2$. Index the moments of $R$ by zero and put $J=\deg R$. The top monomial of the previous input guarantees every exponent from $2$ to $J$ except possibly $J-1$ in $R$. Thus
$$
 J(J-1)/2\le y\mu_0\le c,\qquad J-2\le\sqrt{2c},\qquad
 v_0\le (J-2)^2/4\le c/2.
$$
The variance bound follows by taking the midpoint as a trial center. With $V_0$ the adjusted variance for this lift, $V_0\le r^2$ and $t_0\le\sqrt{2c}\,v_0$. Consequently
$$
 v\le r^2/12+7c/12+1
$$
by $v_0/r\le\sqrt{v_0}$. Every centered exponent of $Q$ has magnitude at most
$$
 U=r/2+\sqrt{2c}+2.
$$
Indeed $\mu_Q-2\le r/2+\sqrt{V_0}/2$ and the upper excess is at most $J+s+2-\mu_Q\le r/2+J-\mu_0+1/2$.

For $y\ge3$ set
$$
 v_*=\frac1{108}+\frac7{12\cdot200}+\frac1{200^2},\qquad
 U_*=\frac16+\frac1{10}+\frac2{200}.
$$
We have $v/c^2\le v_*$ and $U/c\le U_*$. Using $t\le Uv$ and $w\le U^2 v$ in (3) gives
$$
 A(Q)/c^2\le v_*(1+2U_*)^2+2/200^2+48v_*/200^2+8/200^4<3/100.
$$

For $y=2$ the input list is $2,3$. Hence $v_0=1/4,t_0=0,w_0=1/16$, giving $V_0\le9/4,W_0\le81/16$. Now $r=c/2\ge100$ and (1) gives
$$
 4rt\le(9/4)r^2+81/16\le4r^2,\qquad v\le r^2/12+9/8 .
$$
The same endpoint argument with $J=3$ allows $U=r/2+3$. Set $v_*=1/48+9/(8\cdot200^2)$ and $U_*=1/4+3/200$. Using $t\le c/2$ gives
$$
 A(Q)/c^2\le v_*(1+4U_*^2)+4/200^2+48v_*/200^2+8/200^4<27/1000 .
$$

## 4. Finite certificate

Run `python3 skew.py` in this directory. The [program](skew.py) enumerates all parents $Q$ of depth at least two with $c<200$, imposing the exact count cutoff $H(\mu+s)\le199$ at each step. Counts strictly increase. It computes the moments from integer lists and checks (1) at every transition. The [output](skew.txt) gives
$$
 \max_{26\le c<200}27 A(Q)/c^2=573820/700569<1,\qquad
 \max_{5\le c\le25} A(Q)/c=1604338/2033647<1.
$$
For $c\le25$, (3) thus yields $4t_L/m<x$. This suffices by (2) when $x\ge28$. Otherwise $x\le27$. The short parent has width at most $x$ and therefore third moment at most $x$ times its variance. Equality of output variances and nonnegativity of the long correction give
$$
 \frac{m^2}{12}((x/c)^2-1)\le\frac76(x^2/12+3),
$$
using $m\ge x/2$. Since $(x/c)^2-1\ge2/25$, this forces $m^2\le 7\cdot25(27^2/12+3)<110^2$. Enumerate short final shifts below $110$, recovering the other shift uniquely from the common count, and check all legal mode choices. None of the 36,078 equal-count pairs passes the variance test. This completes the comparison.

Finally, one or two steps versus at most two are already identified by [order two](../round12/local.md). The empty path has count one. This proves the claimed uniqueness for two-step histories.

## 5. After a nonempty common prefix

There is a uniform partial extension. Now $x,c$ denote **count ratios** from the end of the common prefix to the respective parents. Suppose the remaining lengths are two and at least three, and the outputs have equal counts and variances. If $c\ge400$ then again $t_S>t_L$. The ratios need not be integers. Here is a proof without a search over prefixes.

Write $\mu$ for the common prefix mean. On the longer continuation let $R$ be the input producing $Q$ as above, with mean $g$, and let $y$ be its count relative to the common prefix. Thus $r=c/y$, $y\ge5/2$ and $g\le r$. The [mean estimate](../round13/ordering.md#1-moments-and-ratios) gives $g\le y+1/y\le29y/25$ by applying it at the last lift entering $R$. Hence
$$
 g^2\le rg\le29c/25,\qquad r\le2c/5,\qquad \mu^2\le 2c.
$$
For the last inequality the first two ratios after the prefix are at least $\mu$ and $\mu/2$, respectively.

We need an upper bound on the centered fourth moment $w$ of $Q$ independent of the degree. For the lift from $R$ use the signed variable $a$ of Section 1. Put $X=a-r$ and denote its second through fifth moments by $V_0,t_0,W_0,L_0$. Then
$$
 V_0\le g^2,\qquad 0\le t_0\le2g^3,\qquad W_0\le27g^4,\qquad L_0\le127g^5 .
$$
Indeed the [moment bounds](../round12/local.md#1-moments) give the first two. For an exponent $J$ of $R$ the same log-concavity argument gives $\mathbb E[(J-1)^h]\le h!(g-1)^h$ by comparing with the rising factorial, whose expectation divided by $h!$ is the $h$th cut coefficient of $R(z)/(zR(1))$. Thus $\mathbb E[(J-g)^4]\le25g^4$ and $\mathbb E[(J-g)^5]\le120g^5$. The doubled-mode corrections are at most $12g^2+2$ and $20t_0$, respectively.

The fourth moment of the output about $(r+3)/2$ bounds $w$ above since its true mean is at least this center and its skew is nonnegative. For a uniform list of length $a$ the fourth moment about its own center is $(a^2-1)(3a^2-7)/240$ by summation of powers. Thus
$$
 \begin{aligned}
 rw
 &\le \mathbb E\left[
 a\left(\frac{(a^2-1)(3a^2-7)}{240}
       +\frac{(a^2-1)X^2}{8}+\frac{X^4}{16}\right)\right]\\
 &\le r^5/80+r^3 V_0/4+r^2t_0/2+rW_0/2+L_0/5 .
 \end{aligned}
$$
The discarded terms are nonpositive even under the signed weights, since $\mathbb E[a^3]\ge r^3\ge r$ and $\mathbb E[aX^2]=rV_0+t_0\ge0$. Using $g\le r$ and (1), the moments of $Q$ satisfy
$$
 \begin{aligned}
 v&\le r^2/12+7g^2/6\le c^2/75+1.36c\le c^2/50,\\
 t&\le8rg^2\le11c^{3/2},\\
 w&\le r^4/80+41r^2g^2\le c^4/3125+56c^2 .
 \end{aligned}
$$
As $x>c$ by [ordering](../round13/ordering.md), $n\ge m\ge(x+3)/2$. Replacing $c+4$ by $c$ in (3) and using these bounds gives
$$
 \frac{4t_L}{nc^2}\le
 \frac1{75}+\frac{1.36}c+\frac{44}{c^{3/2}}+\frac4{3125}
 +\frac{227}{c^2}+\frac{8}{c^4}<0.026.
$$
For the short parent's adjusted variance $V$ before the last step the same variance estimate at ratio $x$ yields
$$
 (x^2-1)/12\le V\le x^2/12+7\mu^2/6+2\le x^2/12+7x/3+2.
$$
Thus $V/m^2\le0.36$ and
$$
 4t_S/m\ge (0.64)^2(x^2-1)/12>0.033x^2>0.026xc>4t_L/m .
$$
This proves the extension.

Consequently any order-three match in this configuration has $c<400$ and $x<400\sqrt{12}$ by the upper half of the ordering estimate. The longer continuation has at most seven letters, since $(5/2)^7>400$. All its shifts except the last are below $400$ and the shorter first shift is below $400\sqrt{12}$. The common prefix itself remains unrestricted in depth. These bounds alone do not reduce this case to a finite search.
