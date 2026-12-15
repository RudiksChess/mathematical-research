# A sign argument for the divisor test

In [the two-step comparison](shallow.md) suppose the common prefix is nonempty, with count $r$, mean $\mu$, half-variance $k$, and third and fourth centered moments $6T,24W$. Write $\eta=k+d$ for first mode $d$ on the short side. At the formal count $a_0=r\eta$, the short-side remainder is
$$
 C=r^2[(2i-1/6)\eta^2-T^2+2\eta(W+d/12+dk)]
 \ \ge -a_0^2/6.
$$
Indeed Cauchy gives $36T^2\le48kW$. We prove that the other side's quartic evaluated at $a_0$ is **strictly below** $-a_0^2/6$. No integrality of $a_0$ is needed. This rules out an identically vanishing divisor in the comparison with every continuation of at least three steps.

## 1. A tighter third-moment inequality

Let $Q$ be the parent before the final step on the longer side, with count $c$, mean $\ell+1$, variance $v$ and third centered moment $t$. We need
$$
 v\ge v_0:=\ell(\ell-1)/3,\qquad
 0\le t\le t_*(v):=\ell(\ell-1)(\ell-2)/2+3v^2/(2(\ell-1)). \tag{1}
$$

Write $Q=\mathcal L(F)$ with $F=z^s K^j P$, $K=z-1+z^{-1}$, $z=(1-u)^{-1}$. Here $P$ is nonempty. Write $M_i$ for the sum of $i$-th powers of exponents in $F$ with its possibly signed weights, so $M_1=c$, $M_2/c=2\ell-1$. The latter follows from the lifted mean. Direct summation from exponent two through exponent $a+1$ for each monomial $z^a$ gives, with $B=M_2/c$,
$$
 v=(B^2-1)/12+(M_3/c-B^2)/3,\qquad
 4ct=M_4-2BM_3+B^2 M_2 .
$$
Here $M_3-cB^2$ is the weighted sum of $a(a-B)^2$ and $4ct$ that of $a^2(a-B)^2$. In the ordinary case both sums are nonnegative. For mode one replace each test $f(a)$ on the padded exponents $a\ge3$ by $f(a+1)+f(a-1)-f(a)$. For the first test the resulting quadratic in $B$ has leading coefficient $a$ and discriminant $16-8a^2$. For the second these are $a^2+2$ and $-8(a^4-5a^2+2)$. Thus both remain nonnegative. This gives the lower bounds in (1).

Put $c_h=[u^h] (Q/(cz))$. We have $c_1=\ell$, $2c_2=v+\ell^2+\ell$ and $c_h=[u^{h+1}]F/c$. We claim
$$
 (c_2-\ell)^2\ge(\ell-1)(c_3-c_2). \tag{2}
$$
These are the adjacent coefficients at indices $2,3,4$ of $F/(cz)$. If $j=0$ or $s\ge2$ this follows from [log-concavity](../round11/collisions.md#3-a-log-concavity-bound-for-arbitrary-paths) since $F/z=z^sK^j(P/z)$.

In the remaining case $s=j=1$, normalize $P/z$ by its constant and denote its first five coefficients by $1,A,B_2,C_3,D_4$. To simplify the next calculation put $b=B_2$, $h=C_3$. We have $A\ge3/2$ and
$$
 A(A+1)/2\le b\le A^2,\qquad (2b^2/A+b)/3\le h\le b^2/A,\qquad D_4\le h^2/b .
$$
The upper bounds are log-concavity. The lower bounds are nonnegative variance and Cauchy applied to the exponent $Y$ in $P/z$, using $\mathbb E Y=A$, $\mathbb E Y(Y+1)=2b$, $\mathbb E Y(Y+1)^2=6h-2b$.

Multiplying by $zK$ with coefficients $1,1,2,3,4,\ldots$, it suffices to show
$$
 (h+b+2A+3)^2-(b+A+2)(h^2/b+h+2b+3A+4)\ge0 .
$$
This is concave in $h$. At the lower endpoint, after multiplication by $9A^2$, the value is
$$
 9A^2(A+1)^2-A^2(A+8)b+8A(A+2)b^2+2Ab^3-8b^3 .
$$
Use $b^3\le A^2b^2$ on the negative term. Using $b\ge A$ in the positive cubic term, the terms of degree at least two in $b$ then contribute at least $(2A+16)Ab^2$, which absorbs the linear term. At the upper endpoint, multiplying by $A^2$ gives
$$
 A^2(A+1)^2-A^2(A+2)b+2A^2b^2+4Ab^2-2b^3 .
$$
Again $b\le A^2$ and $4b\ge A(A+2)$ give positivity. This proves (2). Substituting (2) into $t=6c_3-6(\ell+1)c_2+\ell+3\ell^2+2\ell^3$ proves the upper bound in (1).

## 2. Controlling the argument of the quartic

Put $m=a_0/c$. We claim
$$
 \ell\ge7/4,\qquad 0\le m\le M:=1/2-9/(10(2\ell-1)).
$$
For a three-step continuation let $y$ be its first count ratio, $g$ the resulting mean, $z_1$ the second ratio. Then $y\ge\mu\ge5/2$, $g\ge y/2+3/2+k/y$ and $z_1\ge g$. We also have $g\le y+1/y$ by the [prefix variance bound](../round12/local.md#1-moments) and the mean formula. For first mode one use $\mu\le y-1$, $y\ge7/2$. Hence $y\ge g-1/y$, so
$$
 m\le (g-y/2-3/2+1/y)/g\le 1/2-9/(10g).
$$
Now $2\ell-1\ge z_1\ge g$, giving the claim. For longer continuations the first two steps already give a ratio $a_0/H_2<1/2$ and at least one additional ratio $\ge5/2$ precedes the final step. Thus $m<1/5$. Here $\ell\ge2$ by the minimum-mean argument in [ordering.md](ordering.md), since $Q$ has at least three operations. For three steps the same argument gives $\ell\ge7/4$.

## 3. Strict inequality

In the [quartic formula](../round11/projection.md#4-a-quartic-test-at-arbitrary-depth), divide by $c^2$ and add $m^2/6$. The final mode zero gives the larger value since $m^2<v+1$. By (1) the result is at most
$$
 f(v)=M^4/12+M^2/12+M^2v/2+M t_*(v)/3-v^2/4 .
$$
This is decreasing for $v\ge v_0$ and $f(v_0)<0$. To verify, the two expressions
$$
 75(2\ell-1)^2[v_0(1-2M/(\ell-1))-M^2],\qquad
 -11250(2\ell-1)^4 f(v_0)
$$
have the following coefficient lists in ascending powers of $\ell-7/4$:
$$
 (7637/64,685/2,1005/2,400,100),
$$
$$
 (114085377/8192,19083715/256,19729275/128,2687125/16,2057675/16,101125,71750,30000,5000).
$$
The first also implies $1-2M/(\ell-1)>0$. Thus the desired sign holds uniformly, including for composite and nonunit prefixes.
