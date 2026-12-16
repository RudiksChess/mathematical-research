# Adversarial review of the arithmetic projection

**Rudik Rompich · internal review draft**

I found no counterexample to the [discrete argument](../discrete.md). The [projection claim](../lower-new.md#5-a-stronger-argument-using-all-prefixes-of-a-random-residue) survives the conditioning and endpoint tests below. I would use this discrete route in a manuscript. It bypasses the separate smoothing argument. This review addresses the projection step only. It does not certify the initial supply of records, the transfer to primes or the composite numerical result.

## A quantitative version

Use the sampling and hypotheses of [Section 1](../lower-new.md#1-the-projection-claim), with fixed $k\ge3$, $u,v>0$. Let $N$ be the number of retained vectors and $m=k(k+1)/4$. I obtain the proposed strengthening
$$
 H_2(X\mid S,Y_S)\le (\log_2 N-mvL)_+
       +O\left(\frac{L}{(\ln L)^{1/3}}\right). \tag{A}
$$
Here $H_2$ means Shannon entropy in bits and the implicit constants can depend on the fixed parameters and size bounds. In particular the zero-loss conclusion holds at equality $mv=u$. The proof charges information already present at the lower endpoint of each path. This is useful even for a sparse set of ambiguous digits. The bound concerns average entropy. It gives no uniform bound on the size of an individual fibre.

### 1. Expose the conditional laws

Write $d=\log_2\ell$, $T=uL/d$, $U=\lceil T^{9/10}\rceil$, $W=\lfloor vL/d\rfloor-2U$, $J=W+U$. Retaining the vectors missing a common prime $L^{20}<\ell\le L^{21}$ costs at most one bit by averaging the $O_k(L)$ excluded primes per vector. Each uniform residue $R\bmod\ell^J$ has legal lifts $S$ as in the cited sampling. Indeed the progression has length $Q\ge\ell^U-O(1)$, the [sieve](../../round17/rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) through $L^4$ leaves $\gg Q/\log L$ choices and the remaining exclusions remove only $O_k(Q/L^3+L)$. Thus $H_2(S\mid X)\ge vL-O_k(\log L)$.

* Given $R,w$, choose $A$ uniformly off the first digit of $R$ and $B$ uniformly at valuation $w$ from $R$, independently, with $1\le w\le W$ uniform. Conditional on $w$ each admissible triple $(A,B,R)$ has the same weight. Every $(A,B)$ distinct modulo $\ell$ has exactly $\varphi(\ell^{J-w})$ compatible $R$. Thus $X,A,B$ are jointly independent of $w$ and $X$ is independent of the poles.
* Given $X,A,B,w$, the residue $R$ is uniform on that shell, even when each $X$ has different legal lifts. The unit $t=(B-S)/(\ell^w(A-S))$ is uniform through $J-w$ digits, because $t_0=(B-R)/\ell^w$ is a uniform unit and the inverse is $t_0=t(A-B)/(1-\ell^w t)$. This calculation would fail if $S$ were chosen uniformly among all legal shifts before drawing $R$.
* Given $S,Y_S$, the poles and $w$ add no information about $X$, since they were drawn using only $R=S\bmod\ell^J$ and independent randomness. Use the transformed coordinates $Z_i$ of Section 1. On each line all differences satisfy $\Delta Z_i=\Delta Z_0(\ell^w t)^i$ and $\Delta Z_0=(A-S)^k\Delta X_0$. Thus agreement through any number of digits in either zeroth coordinate is equivalent on that line.
* The *whole* transform is invertible modulo every $\ell^b$. Homogenize the basis in two variables. The pair of forms $x+Ay,x+By$ has determinant $B-A$, a unit. Substitution and its inverse on homogeneous polynomials of degree $k$ are inverse matrices over the residue ring. This will let us charge the low digits of $X_0$ from the unconditional coarse cell of $Z$.

Fix $n\asymp T$ with $\ell^n$ larger than twice all absolute coordinate sizes, before drawing anything. Choose $b$ uniformly in $0,\ldots,n-1$ independently. From here through the endpoint estimate measure information in base $\ell$. Let $I$ be the conditional information of digit $b$ of $X_0$ given its first $b$ digits and $S,Y_S,b$, evaluated at the sample. The line test gives
$$
 H_2(X\mid S,Y_S)=dn\,\mathbb E I,\qquad
 \Pr(I>1+t)\le\ell^{-t}\quad(t\ge0).
$$
The tail bound counts at most $\ell$ outcomes in any digit distribution. Put $\delta=(\ln\ell)^{-1/3}$ and $E=\{I\ge\delta\}$. By the third observation, the same $I$ is obtained for $Z_0$ with poles and $w$ included in the conditioning. The event $E$ depends only on $X,S,b$.

### 2. Audit the differences using rectangles

For the uniform vector law given the poles alone let $R_z(q)$ be the negative log mass of the cell agreeing with $z$ to $\max(0,q_i)$ digits in each coordinate. Write $H(q)=\mathbb E R_Z(q)$, $a=(0,1,\ldots,k)$, $q=b\mathbf1+wa$. For the unit difference $\Delta_i$ and the step $\Delta_{j,h}$ of length $h\ge1$, $i\ne j$, the mixed difference of $R_Z$ is the log of a product of two conditional marginals divided by their joint mass. The marginals refer to one digit and a block of $h$ digits in the coarse cell. The expected ratio is at most one, including zero-probability cells by restricting to the support. Thus the mixed difference of $H$ is nonpositive, and the expected positive part for $R_Z$ is at most $1/\ln\ell$, **independent of $h$**.

For each integer translation $l$, the sum of $-\Delta_i\Delta_j H(q+l)$ over $1\le w\le W$ and all integer $b$ is $O_k(n)$. To check this, sum $\Delta_i H(q+l)$ over $b$ to obtain $M_i(w)\in[0,n]$. In $M_i(w+1)$ shift $b$ by $-i$. Change coordinate $j$ by $j-i$ unit steps in a fixed order to compare with $M_i(w)$. Steps at $j<i$ contribute nonnegative terms, steps at $j>i$ nonpositive ones. Summing in $w$ telescopes to a difference of size at most $n$. For $i=k$ this bounds each positive sum. Proceed down in $i$, using symmetry and the bounds already proved at larger indices to control every negative sum. Each translated step is covered since the initial $l$ is arbitrary and each step's additional translation is fixed. The boundary $w=W+1$ requires only the deterministic cell function.

The signed sum for a rectangle of width $h$ is at most $O_k(hn)$ by telescoping in the second coordinate. Combining it with the positive-part estimate gives
$$
 \mathbb E|\Delta_i\Delta_{j,h} R_Z(q+l)|
     \ll_k h/W+1/\ln\ell. \tag{B}
$$
Here the average runs over the original experiment and $0\le b<n$. Restricting the range of $b$ in the signed sum is legitimate by its sign. No such sign is assumed at a fixed sample.

Take $D=\lceil\ln\ell\rceil\le U$ eventually. Put
$$
 P(q)=D^{-1}\sum_{s=0}^{D-1}R_Z(q+s\mathbf1),\quad
 g_i=D^{-1}\sum_{s=0}^{D-1}\Delta_i R_Z(q+s\mathbf1),\quad
 J_{ij}=D^{-1}(R_Z(q+D(e_i+e_j))-R_Z(q)).
$$
Then
$$
 \mathbb E|J_{ij}-g_i-g_j|+
 \mathbb E|P(q+a)-P(q)-\textstyle\sum_h h g_h|\ll 1/\ln\ell. \tag{C}
$$
For the first difference expand along $i$ then $j$. At the $s$th unit increment align every *other* coordinate with the translate $s\mathbf1$ by one rectangle per coordinate of width at most $D$. Apply (B), with $D/W=o(1/\ln\ell)$. For the second difference expand the steps of $a$ at each translate $s$. At the $r$th increment of coordinate $h$, $0\le r<h$, align other coordinates with the translate $(s+r)\mathbf1$ by bounded rectangles. Replacing the shifted average by the unshifted average incurs mean absolute error at most $2r/D$ since every unit increment is nonnegative with mean at most one.

### 3. Resampling with the correct order of conditioning

For $0<t'<1$, let $p=\Pr(E, J_{ij}<1-t')$. Condition on $A,B,b,w,S,Y_S$ and the first $b$ digits of $Z_0$, then draw two independent vectors from that conditional law. The chance both satisfy the event is at least $p^2$ by Jensen. If the first satisfies $E$, next-digit agreement costs at most $\ell^{-\delta}$. In the other case the zeroth displacement has exact valuation $b$, so both vectors agree at $q$.

The marginal law of the first draw together with $S$ is still the original one. Fix $X,A,B,b,w$ for this first draw **without** conditioning on $S,Y_S$ or the bad event. The second vector must be in one of at most $\ell^{(1-t')D}$ refined cells of the common coarse cell. Each candidate has relative mass greater than $\ell^{-(1-t')D}$ under the original vector law. These candidates therefore depend on the first draw and poles but require no knowledge of $S$. The refined digits fix the two normalized displacements modulo $\ell^D$. Their ratio equals $t^{j-i}$ and admits at most $j-i$ unit roots, by reduction modulo $\ell>k$ and the invertibility of the derivative at every root. The shell law now gives
$$
 p^2\le \ell^{-\delta}+2k\ell^{-t'D}.
$$
Integrate the square-root bound in $t'$ from zero to one to obtain $\mathbb E[\mathbf1_E(1-J_{ij})_+]\ll1/\ln\ell$. All events use the original marginals. In particular we never apply uniformity of the slope conditional on the observed line.

By (C) and the [weighted inequality](../Pairs.lean) applied with the minimum of the pair sums, the nonnegative deficit
$$
 F_w=(m-P(q+a)+P(q))_+
$$
satisfies $\mathbb E[\mathbf1_E F_w]\ll1/\ln\ell$. Indeed $\sum i g_i\ge m\min_{i<j}(g_i+g_j)$ and we can sum the pair deficits over the finitely many pairs. The variable $F_w$ depends on $X,A,B,b,w$ only.

### 4. First bad prefix and lower endpoint

Put $R_b=-\log_\ell\Pr(X_0\equiv x_0\bmod\ell^b)$ at the realized value, using the unconditional vector law. By modular invertibility, $P(b\mathbf1+a)\ge R_b$. The other endpoint is at most $\log_\ell N$. At every fixed $X,A,B,b$,
$$
 \sum_{w=1}^W F_w\ge mW+R_b-\log_\ell N .
$$
Take $r=(\log_\ell N-mW)_+$ and $C=\{R_b>r+\delta W\}$. On $C$ the mean deficit is at least $\delta$.

For fixed $X,b$ write $f(r')=\Pr(E\mid X,b,R=r')$. Let $G$ be the event that every prefix of $B$ through lengths $1,\ldots,W$ has average of $f$ at least $\delta$. The disjoint cells at the first bad prefix have total $f$-mass at most $\delta$ under the uniform residue law. Since $C$ depends only on $X,b$ and $B$ is uniform, $\Pr(C\cap E)=\mathbb E[\mathbf1_C f(B)]$ by averaging the original $R$ distribution. It follows that $\Pr(C\cap E)\le\delta+\Pr(C\cap G)$. On $G$ the mean of $f$ on each shell is at least $\delta-1/\ell$, since removing its excluded next-digit cell changes the average by at most $1/\ell$. Thus
$$
 (\delta-1/\ell)\delta\Pr(C\cap G)
   \le\mathbb E[\mathbf1_E F_w]\ll1/\ln\ell .
$$
This proves $\Pr(C\cap E)=O(\delta)$. In particular $\mathbb E[I\mathbf1_C]=O(\delta)$, by discarding $I<\delta$ and using the digit tail above one.

On the complement of $C$ the event is predictable from the first $b$ digits of $X_0$. Conditioning reduces mean digit entropy on each such prefix, so
$$
 n\mathbb E[I\mathbf1_{C^c}]
 \le \mathbb E\sum_{b=0}^{n-1}
   (R_{b+1}-R_b)\mathbf1_{R_b\le r+\delta W}
 \le r+\delta W+\mathbb E\max_{b<n}(R_{b+1}-R_b).
$$
The last expectation is $O(1)$ by the union bound $n\ell^{-t}$ for exceeding $1+t$ and $\ell>L^{20}$. This is the only overshoot. Multiply by $d$ and use $dW=vL+O(dU+d)$, $dU=o(L\delta)$ and $dn=O(L)$ to conclude (A).

## Scope of the review

The choice of a prime avoiding the exclusions and the cited elementary sieve are the arithmetic inputs to this projection argument. No hypothesis about the independence of a shift and its input is needed after lifting a residue. The bound gives the same zero-loss conclusion used by the existing schedule. That schedule still needs a strict degree margin for position recovery. Removing that margin solely because (A) allows equality would be unjustified.

The [finite checks](projection.py) test the shell conditioning, the lower endpoint accounting and mixed-difference telescoping on small examples. Their [output](projection.txt) is a regression record. These calculations cannot verify an asymptotic theorem.
