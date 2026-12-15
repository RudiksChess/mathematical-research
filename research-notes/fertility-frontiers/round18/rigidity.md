# Two consecutive rational approximants in the exceptional family

**Rudik Rompich · Round eighteen · proof draft for review**

Consider the [exception in the order-two comparison](../round17/rigid.md#4-the-exceptional-grandparent). The short history starts with an ordinary step of count $b$, then takes either final mode $d$. The long history starts at the ordinary list $2,3$ and takes two ordinary steps. Write $c$ for its count immediately before the last step. We count agreements of the normalized jets through degree two, with no coprimality condition on the final record.

**Claim.** The number of matched pairs of this type at output count $a\le Y$ is
$$
 O(Y^{1/1002}).
$$
More generally, a finite Hankel test through size $M+1$ below gives $O_M(Y^{1/(2M+2)})$ for $M\ge2$. The [certificate](rigidity.py) proves the test for $M=500$. This improves the fourth-root count in this exceptional family only. The general two-against-three estimate has a separate contribution of fourth-root size.

## 1. A uniform approximation with an extra factor

Use [the divisibilities and ordering](../round17/rigid.md#4-the-exceptional-grandparent) from Round 17. We have
$$
 1<p=b/c<\sqrt{12},\qquad b\mid c^2-1,\qquad
 m=a/b,\quad n=a/c=pm,\quad k=(c^2-1)/b,\quad 4m=Lc-k
$$
for an integer $L\ge4$. In particular $(b,c)=1$. Indeed $4a\equiv1\bmod c$ implies $4m\equiv-k\bmod c$ since $bk\equiv-1\bmod c$. The lower bound on $L$ follows from $m\ge(b+3)/2$. One immediate test with $h=b-c$ is $b\mid h^2-1$. For $h>1$ it forces $h>\sqrt b$. The argument below includes $h=1$ without a separate expansion.

Write $u=m/c$ and $u_0=(L-1/p)/4$. Thus $u-u_0=1/(4pc^2)$ and $u\asymp L$. Put
$$
 J(p,u)=(p^2-1)u^2-\frac{p^2}2+\frac18+
 \frac{1}{u^2}\left(\frac{p^4}{48}-\frac{1}{768p^2}\right).
$$
At any agreement,
$$
 J(p,u)=O(c^{-2}),\qquad p-1=O(L^{-2}),\qquad c\gg L^2. \tag{1}
$$
For the first estimate multiply the difference of output variances by $12/c^2$. The input variances adjusted by the final modes are
$$
 V_B=(b^2-1)/12+2d,\qquad V_C=(c^2-1)(c^2+3)/(48c^2),
$$
and the ordinary input third centered moments are $0$ and $t_C=(c^2-1)^2/(32c^3)$. The exact equality is
$$
 0=n^2-m^2+6(V_C-V_B)+4t_C/n-3(V_C^2/n^2-V_B^2/m^2).
$$
Divide it by $c^2$ and substitute the displayed moments. The error is uniform since $p$ is bounded and $u\ge3/4$. The other estimates in (1) follow using $p-1\ge1/c$.

The useful improvement is
$$
 |J_L(p)|\ll c^{-2},\qquad J_L(p)=J(p,u_0). \tag{2}
$$
Indeed on the short segment from $u_0$ to $u$ the partial derivative in the second argument is $O(L^{-1})$ by (1). A bound $O(L)$ here would lose one power in the next approximation. On $1\le p\le\sqrt{12}$ we have $J_L'(p)\gg L^2$ for all $L\ge4$. The derivative from the first three terms is at least $p((L-1)^2/8-1)\ge p L^2/128$, and both $p^6/(Lp-1)^2$ and $-1/(Lp-1)^2$ are increasing.

## 2. A single analytic branch

Put $x=1/L$ and
$$
 F(p,x)=3(p^2-1)(p-x)^4
       +(6-24p^2)p^2(p-x)^2x^2+(16p^8-p^2)x^4.
$$
This is $48p^2(p-x)^2 x^2 J_L(p)$. At $(1,0)$ it vanishes with $F_p=6$. Thus a real analytic solution $P(x)$ with $P(0)=1$ exists near zero. Its Taylor coefficients $a_i$ are rational, and the first terms are $1+3x^2+6x^3$. For all sufficiently large $L$ the value $P(1/L)$ belongs to $(1,\sqrt{12})$. The derivative estimate and (2) yield
$$
 \left|\frac bc-P(1/L)\right|\ll\frac{1}{L^2 c^2}. \tag{3}
$$
The finite test concerns this one branch and applies to either $d$.

## 3. Why neighboring approximants exclude a range of denominators

Let $H_r=(a_{i+j+1})_{0\le i,j<r}$. Assume $\det H_r\ne0$ for every $2\le r\le M+1$. There is no condition on $H_1$, which is zero.

For such $r$ let $Q_r(T)=\sum_{i=0}^r q_i T^i$ be monic of degree $r$. Set $A_r(T)$ equal to the polynomial part of $Q_r(T)P(1/T)$ at infinity. Prescribe
$$
 \sum_{i=0}^r q_i a_{i+j}=0\qquad (1\le j\le r).
$$
The coefficient matrix for $q_0,\ldots,q_{r-1}$ is $H_r$, so this determines rational coefficients. Consequently
$$
 E_r(T)=Q_r(T)P(1/T)-A_r(T)=O_r(T^{-r-1}).
$$
For $2\le r\le M$ the coefficient of $T^{-r-1}$ is nonzero, since otherwise $(q_0,\ldots,q_r)$ would be in the kernel of $H_{r+1}$. In particular
$$
 Q_{r+1} E_r-Q_r E_{r+1}= Q_r A_{r+1}-Q_{r+1} A_r
$$
is a polynomial with a finite nonzero limit at infinity. It is a nonzero constant.

Now suppose $L^{r-1/2}\le c\le L^{r+1/2}$ for one such $r$. For **both** $s=r,r+1$, (3) implies
$$
 |b Q_s(L)-c A_s(L)|\ll_M L^{s-2}/c+cL^{-s-1}\ll_M L^{-1/2}.
$$
Each left side is the absolute value of a rational number with denominator dividing one fixed integer independent of $L,b,c$. For sufficiently large $L$ both must vanish, contradicting the nonzero determinant just proved. The intervals cover $[L^{3/2},L^{M+1/2}]$. The lower estimate in (1) therefore gives
$$
 c>L^{M+1/2}\qquad\text{for all sufficiently large }L. \tag{4}
$$
The constants may grow with $M$. This argument needs neither a bound for those constants nor a claim that every Hankel determinant is nonzero.

## 4. Counting and certificate

For $C\le c<2C$ and a fixed $L$, (2) and the derivative bound place every candidate fraction $b/c$ in a single interval of length $O(C^{-2})$. Reduced fractions with those denominators are spaced at least $1/(4C^2)$ apart. This gives $O(1)$ pairs $(b,c)$. The count and shifts are determined by $b,c,L$ and the mode, with at most two mode choices.

By (4), including the bounded values of $L$ in the implicit constant, we have $L\ll_M C^{1/(M+1/2)}$. Also $a=bc u\gg C^2 L$. The contribution at this dyadic scale is at most
$$
 O_M\!\left(\min(C^{1/(M+1/2)},\,Y/C^2)\right).
$$
Sum the increasing and decreasing geometric bounds on opposite sides of their intersection to obtain $O_M(Y^{1/(2M+2)})$.

The [Python certificate](rigidity.py) works modulo the prime $1000003$, checked by trial division. It computes the coefficients through $a_{1001}$ by setting each unknown coefficient temporarily to zero, evaluating $[x^n]F(P(x),x)$, and dividing its negative by six. Indeed the new coefficient enters linearly with multiplier $F_p(1,0)=6$. All denominators are therefore units at the test prime. The program forms $H_{501}$, swaps its first two rows, and performs elimination without further row swaps. Every leading minor of size at least two changes only by a sign under the initial swap, so the nonzero pivots certify every required determinant simultaneously. Run `python3 -B rigidity.py | diff -u rigidity.txt -` here to reproduce [the result](rigidity.txt).

The argument leaves open the existence of any exceptional match and any bound uniform in $M$. In particular the finite certificate alone cannot establish a subpower estimate.
