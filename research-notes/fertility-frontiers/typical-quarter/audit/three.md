# Conditioning on three lifts using the third cumulant

**Rudik Rompich · proposed strengthening for review**

With the [same initial hypotheses](inputs.md) and [fixed-order projection](../discrete.md), I obtain a candidate dyadic exponent $0.05063$ and thus a typical coefficient $0.01265$. The new feature is a third measurement and a bound on the ambiguity it leaves even when its precision is insufficient for exact recovery. The [two-lift calculation](schedule.md) is used at the remaining orders. All inherited asymptotic arguments still require review.

## 1. What the line determines

Fix an order $k\ge5$. Use $M=\lceil 2^{vL}\rceil$ for the current centered shift scale. Let $R,T,H$ be the three preceding scales, most recent first, with exponents $r,s,t$ in bits per $L$. Thus $v>r>s>t>0$. Assume
$$
 (k-2)(v-r)>r,\qquad \lambda=\max(0,2r-s-(k-3)(v-r))<s.
$$
The order-$(k+3)$ representative preceding these three lifts has degree $o(H)$. Set $Z=2^{\lambda L}$. Use $V,C$ for the variance and third cumulant (third central moment) of exponents in the current input, sampled with coefficient multiplicity. Bin the input before the current shift by
$$
 \left(\lfloor R\ln b\rfloor,\ \lfloor V/R\rfloor,\ \lfloor C/(RTZ)\rfloor\right),
$$
where $b=X_0$ is the count.

The [line comparison](schedule.md#1-two-measurements-known-to-the-output) for a fixed centered shift and exact output determines the first two bin indices up to bounded ambiguity. It also bounds the change of $X_i/b$ by $O_k(R^i(R/M)^{k-i})$ for $1\le i\le3$. The same bound at $i=3$ holds for the change of $C$ by expanding the third central moment and using $|X_i|/b\ll R^i$. Since
$$
 R^3(R/M)^{k-3}\ll RTZ,
$$
the third index also has only bounded ambiguity. The entropy cost for the entire bin given the shift and exact output is therefore $O_k(1)$ bits.

## 2. A smooth description of three successive lifts

Fix a particular order-$(k+3)$ representative of count $b_0$. Denote the padded exponent means for its three successive lifts by $h,y,x$ in chronological order, in the intervals $[H,2H),[T,2T),[R,2R)$ respectively. Their integer parts are the centered shifts. The final count is $b=b_0 h y x$.

For an ordinary lift with padded mean $m$ and input cumulants $V_0,C_0,D_0$ of orders two through four, the output cumulants satisfy
$$
\begin{aligned}
 V_+&=(m^2-1)/12+V_0/2+C_0/(3m)-V_0^2/(4m^2),\\
 C_+&=mV_0/4+C_0/2+D_0/(4m)-V_0 C_0/(2m^2)+V_0^3/(4m^3).
\end{aligned} \tag{1}
$$
Here $D_0$ is the fourth central moment minus $3V_0^2$. Indeed set $a(q)=mq+V_0q^2/2+C_0q^3/6+D_0q^4/24+\cdots$ for the logarithm of the padded moment generating function. The lifted log moment generating function is
$$
 2q+\log\frac{a(q)}{mq}
   +\log\frac{e^{a(q)}-1}{a(q)}
   -\log\frac{e^q-1}{q}.
$$
Use $\log((e^q-1)/q)=q/2+q^2/24+O(q^4)$ and multiply the coefficients by the corresponding factorials.

In this section $O_*(A)$ bounds a function and each of its first derivatives in $\ln h,\ln y,\ln x$ by a constant times $A$, over the real box of parameters. There is a smooth extension agreeing at the allowed lifts. For a step at scale $P$ with independent padded mean $m\in[P,2P]$, if the previous centered moments of each required order $j$ are $O_*(P^j)$, the raw output moment of order $j$ is also $O_*(P^j)$. Indeed it equals
$$
 \mathbb E\left[\sum_{i=2}^{m+W+1}i^j\right]/m
$$
at allowed parameters, with $W$ the previous centered exponent. Extend the sum by its polynomial of degree $j+1$ in $m+W$ and use the previous moments up to order $j+1$ to interpret the expectation. This gives the bound by polynomial expansion and the product rule. Centering and passing to cumulants preserve it. Starting from the fixed representative with moments through order six bounded by its support diameter to each power, we obtain orders through five after the first lift and through four after the second. No derivatives of integer parts are used.

After the first lift the cumulants of orders $2,3,4$ are $O_*(H^2),O_*(H^3),O_*(H^4)$. Thus after the second lift (1) gives $V_2=y^2/12+O_*(H^2)$, while $C_2=O_*(T^3)$ and $D_2=O_*(T^4)$. Applying (1) again yields
$$
 V=x^2/12+O_*(T^2),\qquad
 C=xy^2/48+O_*(RH^2+T^3). \tag{2}
$$
The error in the latter estimate is $o(RT^2)$ including its log derivatives.

## 3. Counting possibilities in one bin

For two histories from this fixed representative in a single bin put $a=|\ln(x/x')|$, $d=|\ln(y/y')|$, $e=|\ln(h/h')|$. The count bin gives $e\le a+d+1/R$. The variance bin and (2) give
$$
 a\ll 1/R+(T/R)^2(a+d+e).
$$
The last bin gives
$$
 |\ln(x/x')+2\ln(y/y')|\ll Z/T+o(1)(a+d+e),
$$
since $xy^2,x'y'^2\ge RT^2$ and the correction is Lipschitz as in (2). It follows by the triangle inequality and absorption that $a+d+e\ll Z/T$, so $|y-y'|\ll Z$.

Partition this range of $y$ into $O(Z)$ intervals of length one. Within an interval we have $d\le1/T$. Returning to the variance inequality gives $a\ll1/R+T/R^2=O(1/R)$, and then $e=O(1/T)$. Hence $|x-x'|\ll1$ and $|h-h'|\ll H/T=o(1)$. All three integer parts have only boundedly many possibilities in the interval. Given the original representative and three integer parts the entire history is determined. Thus a bin contains at most
$$
 O_k(2^{\lambda L})\times \#\{\text{order-}(k+3)\text{ representatives}\}
$$
inputs. This last subdivision of $y$ serves only to bound multiplicity inside a bin and need not be recovered from the output.

## 4. Explicit budget

Use [the two-lift schedule](schedule.md#4-a-finite-schedule) through step 199 inclusive, including its original start at $K=2^{240}$. Use the same two-lift update at steps 4 and 3. For $198\ge k\ge5$ let $r=v_{k+1},s=v_{k+2}$ be the **actual chosen exponents**, $m_k=k(k+1)/4$, $\eta=1.001$ and set
$$
 v_k=\eta\max\left\{\frac{k-1}{k-2}r,\quad
 \frac{B_{k+3}}{m_k},\quad
 \frac{B_{k+3}+(k-1)r-s}{m_k+k-3}\right\},
 \qquad B_{k-1}=B_k+v_k .
$$
The choices ensure $m_k v_k>B_{k+3}+\lambda$ for either sign of $2r-s-(k-3)(v_k-r)$. The [rational check](three.py) verifies $\lambda<s$ at every step, with positive loss only at orders five and six. The starting indices ensure $r,s$ use computed values rather than surrogate upper bounds, important because $s$ enters with a minus sign. The degree margin holds throughout.

Consequently [the entropy argument across bins](schedule.md#3-entropy-across-bins) applies with a fixed cardinality exponent strictly between $B_{k+3}+\lambda$ and $m_kv_k$. There is no additional factor of $Z$ in the mass calculation. Its cost was already included in the hypothesis needed to get $o(L)$ conditional entropy within each bin. Every step still gains $v_kL-o(L)$ bits while increasing log count by at most $v_kL+O(1)$.

The [exact output](three.txt) gives a log-count coefficient below $A=2.793$. For reciprocal mass use the same actual gain cancellation as before to retain $s_0=0.298$. Taking $Y=5.885$, one has
$$
 Y-2A-s_0=0.001,\qquad
 4(0.01265)<0.05063<s_0/Y.
$$
The [prime and collision argument](inputs.md#3-prime-distribution-and-collisions) then gives the proposed
$$
 U(2y)-U(y)\ge y^{0.05063}
$$
eventually, and [the transfer](../transfer.md) would give $0.01265$. This is a proof draft. The finite checks include (1) along 180 sequences of three lifts, without establishing the asymptotic estimates.
