# Arithmetic projection by pairs of consecutive coordinates

**Rudik Rompich · Round eighteen · proof draft for review**

With the [ordinary law](analytic.md) of exponent $33/25$ the proposed estimate for the [common-series inventory](../round17/power.md) is
$$
 V(y)-V(y/2)\ \ge\ y^{27/10^7}
 \qquad\text{for every sufficiently large real }y.
$$
With the [two-mode law](analytic.md) of exponent $57/40$ we get, over eligible words without requiring coincident cut series,
$$
 W(y)-W(y/2)\ \ge\ y^{65/10^7}
 \qquad\text{for every sufficiently large real }y.
$$
With just the [previous ordinary law](../round17/power.md#1-the-entropy-requirement) of exponent $32/25$ the same argument gives exponent $19/10^7$ for the difference of $V$. No practical cutoff is given. Logarithms are base two except where the base $p$ is indicated.

The change concerns the descent from very large fixed order to moderately large fixed order. We use a pair of consecutive coordinates to read a shift modulo a prime power. The resulting lower bounds on information in many separate pairs are charged to a single integral. The integral uses the sign of conditional mutual information, with an error estimate for the sign at individual samples. The earlier [prime-power projection](../round17/rootadic.md) still handles the descent from growing order to the first fixed order.

## 1. A fixed-order estimate

Fix $k\ge2050$ independently of $L\to\infty$, and fix $\lambda>0$. At most $2^L$ distinct integer vectors $X=(X_i)_{i=0}^k$ are given, with $0\le X_0\le 2^{O(L)}$. Let $Y_s$ identify exactly the lines parallel to $(1,-s,\ldots,(-s)^k)$. As in the earlier projection, each vector may exclude one residue of $s$ at each prime in its own list of $O(L)$ primes.

**Claim.** Some integer $s\ge2$ with $\log s\le\lambda L+o(L)$ gives at least
$$
 \#\{\text{vectors}\}\ \cdot 2^{-6.04 L/(\lambda k^3)-o(L)}
 \tag{1}
$$
different images among the vectors allowing $s$. Errors may depend on $k,\lambda$ and the fixed size constants. Only nonempty families need be considered.

Choose $L^{20}<p\le L^{21}$ prime missing from the lists of at least half the vectors. Keep those vectors and let $X$ be uniform on them. Put
$$
 d=\log p,\qquad T=L/d,\qquad W=\lfloor\lambda T\rfloor,
 \qquad U=\lceil T^{9/10}\rceil.
$$
Choose $w$ uniformly in $\{0,\ldots,W-1\}$ independently of $X$. Take $S=p^w t$ with $t$ conditionally uniform among the integers $2\le t<p^U$ prime to $p$ giving allowed shifts. The [same sieve](../round17/rootadic.md#2-one-step-parameters) gives at least $p^U/L^3$ choices for each $X,w$. In particular any residue modulo $p^j$, $0\le j\le U$, has probability at most $L^3 p^{-j}$ for $t$ given $X,w$.

Write $Y=Y_S(X)$, and $Z_b=X_0\bmod p^b$ for nonnegative integers $b$. Let $n=\lceil C T\rceil$ with $C$ large and fixed so $Z_n$ determines $X_0$. Fixing $Y,S,X_0$ determines $X$. In base-$p$ information units define
$$
 I_D(b)=-D^{-1}\log_p\Pr(Z_{b+D}\mid Z_b,Y,S,w)
$$
where the probability is taken at the sampled value. In averages over $b$, draw $b$ uniformly in $0,\ldots,n-1$, independently of everything else. The chain rule gives
$$
 H(X\mid Y,S,w)/d=n\,\mathbb E I_1(b).
 \tag{2}
$$
Here and below $H$ is entropy in bits. Since $H(X\mid S,w)\ge H(X)-3\log L$, bounding (2) suffices, by taking the largest available image.

## 2. Reading a shift from a pair

For a vector $v\in\mathbb R^{k+1}$ write $G_v(X)$ for the vector of residues of $X_i$ through $\max(0,\lfloor v_i\rfloor)$ digits in base $p$. Set
$$
 R_x(v)=-\log_p\Pr(G_v(X)=G_v(x)).
$$
This uses the original law on the retained vectors. In particular $0\le R_x\le T$. Put $v_i=b+iw$. For a consecutive pair $J=\{i,i+1\}$ let
$$
 A_J=\big(R_X(v+D\mathbf1_J)-R_X(v)\big)/D.
$$

We can take dyadic $D$ between $T^{3/4}$ and $T^{7/8}$ and $h=o(D)$ growing to infinity so that
$$
 \mathbb E|I_h(b)-I_D(b)|=o(1),\qquad
 \mathbb E I_D(b)=\mathbb E I_1(b)+o(1).
 \tag{3}
$$
Indeed $I_D$ is the forward average of $D$ consecutive $I_1$'s. Each $I_1$ has second moment $O(1)$ by the conditional tail bound $\Pr(I_1>1+t)\le p^{-t}$ from its alphabet size. Forward shifts of the averaging interval cost $O(D/n)$ in first and second moments. For dyadic $a$ the mean square difference of $I_a(b)$ and $I_{2a}(b)$ equals $\mathbb E I_a^2-\mathbb E I_{2a}^2+O(a/n)$, by writing the second variable as the average of the first and its translate. These differences sum to $O(1)$ in the indicated range. Partition the dyadic scales into disjoint runs of $\lfloor(\log T)^{1/4}\rfloor$ successive doublings, ignoring an incomplete run. In a run of smallest sum, Cauchy gives a mean square difference of the two ends $O((\log T)^{-1/2})$. Use those ends for $h,D$.

For any fixed $0<\epsilon<1/4$,
$$
 \Pr\big(I_D\ge\epsilon,\ A_J<1+I_D-\epsilon\big)=o(1).
 \tag{4}
$$
To see this, by (3) we can require $I_h\ge\epsilon/2$. Also $I_D>2$ has probability at most $p^{-D}$. Subdivide $[\epsilon,2]$ into finitely many intervals of length at most $\epsilon/4$. For one with lower endpoint $a$ consider the event
$$
 E=\{I_h\ge\epsilon/2,\ I_D\ge a,\ A_J<1+a-\epsilon/2\}.
$$
Given $b,w,S,Y,Z_b$, draw a second independent sample $X'$ of the same conditional law. The probability both satisfy $E$ is at least $\Pr(E)^2$. The probability the first satisfies $E$ and both $Z_{b+h}$ agree is at most $p^{-\epsilon h/2}$.

Now fix $b,w,X$ **before** drawing the shift. Both samples have the same $G_v$ since they lie on a common line and agree in $Z_b$. In this coarse cell there are at most $p^{(1+a-\epsilon/2)D}$ possible refined cells satisfying the bound on $A_J$, by their conditional masses. For each refined cell of $X'$ the displacement in the two coordinates after dividing by $p^{b+iw}$ and $p^{b+(i+1)w}$ respectively is fixed modulo $p^D$ and equals
$$
 (\alpha(-t)^i,\ \alpha(-t)^{i+1}),\qquad \alpha=(X'_0-X_0)/p^b.
$$
When the two $Z_{b+h}$ differ, $\nu_p(\alpha)<h$. Taking the ratio after removing the common power of $p$ determines $t$ modulo $p^{D-h}$. This costs probability at most $L^3p^{-D+h}$. Given that shift, either coordinate determines $\alpha\bmod p^D$, so the probability of the required $Z'_{b+D}$ with $I'_D\ge a$ is at most $p^{-aD}$. Multiplying and summing gives
$$
 \Pr(E)^2\le p^{-\epsilon h/2}+L^3 p^{h-\epsilon D/2}=o(1).
$$
This proves (4). In particular it is important that the refined cells are counted with the original law and that the final digit cost uses the conditional law.

## 3. An integral of squared index gaps

We need simultaneous control of the $A_J$. Smooth $R_x$ by independently adding offsets to the coordinates of its argument. Each offset has density $B^{-1}\psi(u/B)$, where $B=T^{2/3}$ and $\psi$ is a fixed nonnegative unimodal smooth density supported in $(0,1)$. Denote this smooth function by $F_x$. We also allow a further independent translation adding the same random number of size $O(T)$ to all coordinates, with distribution independent of $x$. All statements of this section hold for either choice. Suppress $x$ in derivatives and write $F_i=\partial_i F_x$, $F_{ij}=\partial_i\partial_j F_x$.

The functions are nondecreasing in each coordinate. The following estimate is uniform in $v$ for $i\ne j$,
$$
 \mathbb E_X (F_{ij}(v))_+ = O(B^{-2}). \tag{5}
$$
Indeed mixed differentiation of the two smoothing kernels writes $F_{ij}$ as an integral of rectangular differences of $R_X$ with nonnegative weights of total $O(B^{-2})$. Explicitly split each signed derivative kernel into its equal-mass positive and negative parts and pair their arguments in increasing order. One may choose $\psi$ increasing and then decreasing so that the positive part of $-\psi'$ lies to the right of the negative part. For any such rectangle condition on the lower corner's residues. If $A,C$ are the two additional strings of digits, the rectangular difference (upper corner plus lower minus the two others) is
$$
 \log_p\frac{\Pr(A)\Pr(C)}{\Pr(A,C)}
$$
in that conditional law. The conditional expectation of $p$ raised to this difference is at most one by summing on the support. The expected positive part is thus at most $1/\ln p$. This proves (5), including after the additional translation.

On the plane $v_i=b+iw+u_i$ for **any fixed offsets** $u_i$, now with real $b,w$, put
$$
 C_0=\sum_i F_i,\qquad G=\sum_i i F_i,\qquad J_2=\sum_i i^2 F_i.
$$
Then $F_b=C_0$, $F_w=G$ (subscripts $b,w$ denote derivatives along the plane), and
$$
 \partial_w G=\partial_b J_2-\sum_{i<j}(j-i)^2F_{ij}.
$$
Integrate in $b$ over the real line. All derivatives vanish for sufficiently large $|b|$ since the sample space is finite and all offsets are bounded. The functions
$$
 M(w)=\int G\,db,\qquad P(w)=\int (T-F)G\,db
$$
lie in $[0,kT]$ and $[0,kT^2/2]$ respectively since $0\le G\le k F_b$ and $0\le F\le T$. Differentiation and integration by parts give
$$
 \begin{aligned}
 M'(w)&=-\int\sum_{i<j}(j-i)^2 F_{ij}\,db,\\
 P'(w)&=\int \sum_{i<j}(j-i)^2\big(F_iF_j-(T-F)F_{ij}\big)\,db .
 \end{aligned}
 \tag{6}
$$
Here $C_0J_2-G^2=\sum_{i<j}(j-i)^2 F_iF_j$.

For our application the vectors also satisfy $\log(2+|X_i|)=O_k(L)$, so the $b$ range with nonzero derivatives when $0\le w\le W$, $|u_i|=O(T)$ and additional translations of size $O(T)$ has length $O_k(T)$. This extra size hypothesis may be imposed in (1). Alternatively first reduce the vectors modulo $p^{\lceil n+kW+4T\rceil}$ for purposes of computing $R$ only, leaving $X,S,Y$ unchanged. On the boxes used below this gives exactly the same $R$. Thus (5) bounds the expected integral of each positive part on the strip by $O_k(T^2/B^2)=o(T)$. Integrating (6) from $0$ to $W$ gives
$$
 \begin{aligned}
 \mathbb E\int_0^W\int_{\mathbb R}|F_{ij}|\,db\,dw&=O_k(T)\quad(i\ne j),\\
 \mathbb E\int_0^W\int_{\mathbb R}\sum_{i<j}(j-i)^2 F_iF_j\,db\,dw
 &\le kT^2/2+o(T^2).
 \end{aligned} \tag{7}
$$
The first follows by writing $|f|=-f+2f_+$ in the weighted sum. The second uses only the positive parts of $F_{ij}$ to bound the error, since $T-F\ge0$.

## 4. Comparing the derivatives with the digit test

Use $F$ first with just the independent offsets. Let $\bar F$ include also a common uniform translation in $[0,D]$. Couple the original integer $b,w$ with independent uniform fractional parts, writing $\tilde v_i=\tilde b+i\tilde w$. Thus $(\tilde b,\tilde w)$ is uniform on $[0,n]\times[0,W]$. For each pair $J$ we claim
$$
 \mathbb E\left|A_J-\sum_{i\in J}\bar F_i(\tilde v)\right|=o(1).
 \tag{8}
$$
First replace both $R_X$ values in $A_J$ by $F_X$ at the corresponding arguments with $v$ replaced by $\tilde v$. The additional expected information at either endpoint is at most $(k+1)(B+k+2)$, since refining a residue by one digit adds at most one unit of entropy in expectation. Both endpoints have moved only in the increasing direction and $B=o(D)$.

By the fundamental theorem of calculus the resulting quotient equals
$$
 D^{-1}\int_0^D\sum_{i\in J} F_i(\tilde v+t\mathbf1_J)\,dt.
$$
For each $t$ replace $\tilde v+t\mathbf1_J$ by $\tilde v+t\mathbf1$. For $i\in J$ the change of derivative is bounded by
$$
 \int_0^t\sum_{j\notin J}|F_{ij}(\tilde v+t\mathbf1_J+u\mathbf1_{J^c})|\,du.
$$
At fixed $u,t$ the expected integrand is $O_k(T/(nW))$ by the first bound of (7) with fixed offsets. Hence the expected cost is $O_k(D/T)=o(1)$, proving (8). There is no assertion that conditional information is pointwise monotone when other coordinates are revealed.

Take $m=\lfloor k/2\rfloor$ disjoint pairs $J_a=\{2a,2a+1\}$, $0\le a<m$. On $I_D\ge\epsilon$, outside an event of probability $o(1)$, (4) and (8) give
$$
 \sum_{i\in J_a}\bar F_i(\tilde v)\ge 1+I_D-2\epsilon
$$
for every pair. Let $D_m=\sum_{r=1}^{m-1}(m-r)(2r-1)^2$. Since all derivatives are nonnegative, the integrand on the second line of (7) for $\bar F$ is at least $D_m(1+I_D-2\epsilon)^2$ on this good event, for $0<\epsilon<1/4$. Using $(1+t)^2\ge4t$, the bounded second moment of $I_D$, and sending $\epsilon$ down to zero after $L\to\infty$, we get
$$
 4D_m\,\mathbb E I_D\le \frac{kT^2}{2nW}+o(1).
$$
This uses only the integration over $0\le\tilde b\le n$ in the nonnegative integral. Now (2) and (3) bound the loss in bits by
$$
 \frac{kL}{8D_m\lambda}+o(L)\le \frac{6.04 L}{\lambda k^3}+o(L).
$$
Indeed $D_m\ge(m^4/3)(1-2/m)(1-1/m^2)$ by summation, and $m\ge(k-1)/2$ suffices for $k\ge2050$. This proves (1).

## 5. Budgets for the descent

Choose $\sigma=33/25,32/25$ or $57/40$. The corresponding letter law with that exponent gives the [private prime input](../round17/private.md#5-the-input-and-an-explicit-consequence). For the new laws use the same start $L(B_4)$, with $L$ here denoting the lift operator. The new alphabet is still fixed. The [prime order proof](../round11/survival.md) uses a fixed upper bound for multiplier degrees and a strictly positive drift, so increase $D_0$ there to $10^6$, replace 96 by 300 in the clearing polynomial, and take the drift smaller than $\min_p(1-\mathbb E e_p)$. The 40 reductions still give $n^{2-40/8+o(1)}$. The ordinary case allows $B_6$ since no doubled letter is present. In the two-mode case impose $d m_2m_3=0$ as in the [inverse for the enlarged alphabet](analytic.md#1-where-the-larger-alphabet-breaks-and-how-to-repair-it). The initial $m$ regular steps have degree $O(m)$, even with both modes, and the $O(m^{1/4})$ ordinary restoration shifts of size at most $2n^{3500}$ keep degree below $n^{4000}$ for $m=O(n)$. The last restoration supplies consecutive support. No separation at an unspecified order is used.

Use log parameter $4L/\sigma$ in the private prime construction, thinning to at most $2^L$ exact records. The resulting log cardinality is $L-o(L)$, log count at most $L/\sigma$, and log degree $O(\log L)$. First descend to an arbitrarily large **fixed** order $K_*$ by [the earlier projection](../round17/rootadic.md#1-statement) with its log parameter $4L/\sigma$. This produces units at cost $O(L/\sqrt{K_*})+o(L)$ both in log cardinality loss and log count increase, with log degree $O(L/K_*^{3/2})+o(L)$. Retain one representative per normalized class, hence different exact records.

For $k=K_*,\ldots,K+1$ apply (1) with $\lambda=(5/2)k^{-3/2}$. Keep exact records and use the variance determinant exclusions for units as before. Log counts and log degrees remain $O_{K_*}(L)$ since each degree increases by $s+1$ and the count ratio is at most $s+\deg P$. The number of listed primes is therefore $O_{K_*}(L)$. Up to step $k$ the log degree and the log count ratio at that step are bounded by
$$
 \frac{5 L}{2 k^{3/2}}+O(L/K_*^{3/2})+o(L)
$$
by bounding the sum of the shifts with the largest allowed scale. At order $K$ normalize once more, losing at most the log of one plus the degree because means in the same class differ by integers. Since $\sum_{k>K} k^{-3/2}\le 2/\sqrt K$, we can use the following limiting budgets with arbitrarily small positive slack by taking $K_*$ sufficiently large **before** $L\to\infty$.
$$
 \begin{aligned}
 \log H/L&\le 1/\sigma+5/\sqrt K,\\
 \log\deg P/L&\le 5/(2K^{3/2}),\\
 \log\#\text{normalized records}/L&\ge
 1-\frac{2\cdot6.04}{2.5\sqrt K}-\frac5{2K^{3/2}}.
 \end{aligned}
$$
The first two columns of bounds $b,r$ below are strict upper budgets for log count and degree divided by $L$. The lower bound for log reciprocal mass divided by $L$ exceeds $s_0=0.0648$ in the first two cases and $s_0=0.0809$ in the third, with strict slack.

| $\sigma$ | $K$ | $b$ | $r$ | order-two bound $A$ | final $Y$ |
|---|---:|---:|---:|---:|---:|
| $33/25$ | 3073 | 0.8479 | 0.000015 | 11850 | 23800 |
| $32/25$ | 4097 | 0.8595 | 0.000010 | 16900 | 34000 |
| $57/40$ | 2049 | 0.8123 | 0.000027 | 6150 | 12320 |

Use the [simultaneous inverse finish](../round17/rootfinish.md#2-a-finite-recursion). For $k>2$ put $d=\lfloor(k-1)/2\rfloor$, $q=k-d$, and update the limiting budgets by
$$
 v=\max\bigg\{\frac{k-2d+1}{k-2d}r,\frac{b+kr}{q+1}\bigg\},\qquad
 (k,b,r)\longleftarrow(q,b+dv,v).
$$
At $d=1$ this is the single-step formula since $q+1=k$. Use the actual finite recursion with the added $\sqrt L$ in the shift logarithm as in the linked proof. All stages and all inverse constants are fixed, each shift range has exponentially many choices, and the determinant sieve loses only $O_K(\log L)$ in log mass. The [exact calculation](arithmetic.py) gives the strict upper bounds $AL$ on both log count and log degree at order two, with [intermediate ceilings](arithmetic.txt).

Thin to reciprocal mass between $2^{s_0 L}$ and $2^{s_0 L}+1$. Take all unit ordinary lifts to counts in $(y/2,y]$ with $y=2^{YL}$. Every pair of distinct inputs costs at most $2^{o(L)}$ duplicate counts by the [nonzero determinant argument](../round11/projection.md#1-one-fewer-coefficient). There are at most $2^{AL}(2^{s_0 L}+1)$ inputs and each duplicate costs at most $2/y$. Thus $Y>2A+2s_0$ makes the loss $o(1)$. The sieve retains mass at least $2^{s_0 L-o(L)}$ before merging. The last lift supplies the fresh maximum, positive prefix and length bound, with common cut series throughout for the first two rows and positivity under both rules throughout for the third. All stated exponents are strictly less than $s_0/Y$ in the respective rows. Taking $L=(\log y)/Y$ covers every sufficiently large cutoff.

## 6. Audit of the earlier arithmetic chain

I found no counterexample or missing hypothesis blocking the common-series exponent in the [previous finish](../round17/rootfinish.md). The following details matter to this conclusion.

* **Resultant and private primes.** In the [private prime proof](../round17/private.md), equal shifts are essential to eliminate $z^s$ with a polynomial of degree at most $n^{4000}$. The norm of the nonzero algebraic integer $P(\rho)$ has absolute value at least one, so the norm bound uses no lower estimate for individual conjugates of $P(\rho)$. Consecutive support excludes unit-circle roots and monicity excludes proportional distinct inputs. The Hensel step lifts a root of one factor. Privacy in the second list makes every other factor invertible at the lifted integer. Divisibility of the product difference by $(z-1)^{k_0+1}$ is integral since that divisor is monic. Omitting the prime indices would invalidate the comparison. Indices have logarithmic cost even for one enormous final prime. Deletion patterns cost at most $r$ bits and the discarded inputs cost $o(r)n=o(L)$, so an ordered product ambiguity cannot absorb the claimed entropy.
* **Growing orders.** The graph orientation in [the earlier projection](../round17/rootadic.md) counts colors, not neighbors. Its conditional sampling estimate uses exchangeability given the actual shift, line and low digits. The bound on an outgoing color instead conditions on the first vector only. This is legitimate because the graph was fixed first. The threshold count uses a half-open interval at each crossing, giving eight rather than nine levels. The integer slope count includes the additive one. Dropping it would leave a gap when $B/k$ is small. Its resulting error sums to $O((L^2 k_0\log L)^{1/3})=o(L)$ at the private construction's starting order. The fixed-order estimate above is not asserted uniformly up to $k_0$.
* **Block matrices.** In the [block inverse](../round15/blocks.md) the paired determinant after allocating the largest two rows to the last variable has leading coefficient $(j)_i(j+1)_i$ up to sign. Allocating the rows recursively leaves $j\ge i$ even at $k=2d+1$. The first matrix uses exactly $2d+2$ rows including the two input columns. Its multipliers can be treated as separate unknowns even when the input mass difference occurs twice. The reversed comparison is needed to cancel $H_0+H'_0$ in bounding the location difference. Under reversal both reference systems remain within the perturbation budget since the new $\delta$ changes sign. Once locations agree, the final location difference is $h/M$, and adjacent differences recover shifts $2,\ldots,d$. In the third matrices multiplying by $M^r$ leaves denominator $M^{k-d+1}$ and numerator containing $R^{k-d+1+r}\le R^k$. Thus one must keep $b+kr$ in the budget even at equal locations. The last input comparison uses normalized uniqueness only after all removed terms agree.
* **Final collisions.** The zero determinant case uses $\gcd(N,b)=1$ because $N\equiv-D^2\bmod b$ and the parent is a unit. It first forces the same parent count, then exact equality of the new means at the common output count. This removes the aligning power of $z$ before reversing the last lift. One representative per normalized parent class is essential. A fixed number of sieve losses $O_K(\log L)$ and the constant in each block interval are harmless only in the order of limits specified in Section 5.

The checks here are mathematical arguments and finite arithmetic certificates. They do not constitute formal verification of the projection, the word identities or the probabilistic supply.
