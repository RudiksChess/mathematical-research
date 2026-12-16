# A lower estimate via two random translations of the moment curve

**Rudik Rompich · proof draft for review**

**Strongest proposed result.** [Section 7](#7-using-every-pair-of-coordinates) gives a dyadic exponent $0.04445$ and typical coefficient $0.0111$ via a common event across random residue prefixes and a test on every pair of coordinates. For this proof read Sections 1–2 through equation (5), the application to shifts in Section 3, then Sections 5–7. The initial smaller bound supplies a separate argument. See also the [discrete proof of the projection step](discrete.md). Lean checks [the weighted inequality](Pairs.lean) used in Section 7. The complete results await verification.

For the [eligible sets](transfer.md), I propose the following improvement to [the many-shift estimate](shifts.md).
$$
 \sum_{y<p\le 2y,\ p\ {\rm prime}} |S_p|/p\ \ge\ y^{0.0002805}
 \quad\text{for every sufficiently large real }y. \tag{1}
$$
The [transfer](transfer.md) would then permit $c=0.000070$ for both the number and size of large entries outside a power-saving exceptional set of integers, hence on a relative density one set of primes. This remains much smaller than $1/4$.

This is a proposed deduction from the earlier high-order input, arithmetic projection, inverse and progression estimates. The new argument recovers the full logarithmic number of usable shifts in the projection step and reduces its entropy-loss constant. All logs below are in bits except where a different base is specified.

## 1. The projection claim

Fix $k\ge130$, $u,v>0$, and take $L\to\infty$. Let $X$ be uniform on distinct integer vectors $(X_0,\ldots,X_k)$ having $O_k(L)$ bits per entry, with family size at most $2^{uL}$. Write $Y_S(X)$ for the image identifying the lines parallel to $(1,-S,\ldots,(-S)^k)$. Assume that each $X$ may forbid one residue of $S$ at each of $O_k(L)$ primes, with the lists and residues allowed to depend on $X$.

After keeping at least half the vectors there is a sampling law on allowed shifts $M\le S<2M$, $M=\lceil2^{vL}\rceil$, such that, for the uniform retained input,
$$
 H(S\mid X)\ge vL-o(L),\qquad
 H(X\mid S,Y_S(X))\le\frac{2.04\,u^2}{vk^3}L+o(L). \tag{2}
$$
Here $H$ denotes Shannon entropy. The application will use the fact that $S$ is recoverable up to bounded ambiguity together with the exact output. A single good shift would discard the first term in (2).

### Sampling residues before choosing coordinates

Choose a prime $\ell\in(L^{20},L^{21}]$ missing from at least half the lists by averaging, and restrict to those inputs. Put
$$
 d=\log\ell,\quad T=uL/d,\quad U=\lceil T^{9/10}\rceil,\quad
 W=\lfloor vL/d\rfloor-2U,\quad J=W+U .
$$
Pick $R$ uniformly modulo $\ell^J$ independently of $X$. Choose $S$ uniformly from the allowed shifts in the interval congruent to $R$. Each such subinterval in the progression parameter has length $M/\ell^J+O(1)\ge\ell^U-O(1)$. The [elementary sieve](../round17/rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) through $L^4$, then a union bound on the remaining $O_k(L)$ forbidden primes, gives $\gg_k M/(\ell^J L^2)$ choices uniformly in $X,R$. Multiplication by $\ell^J$ preserves the single exclusions. Since $S$ determines $R$, the chain rule gives $H(S\mid X)\ge\log M-O_k(\log L)$.

Independently choose $w$ uniform on $1,\ldots,W$. Given $R,w$ choose $A,B$ independently, uniformly among residues modulo $\ell^J$ with
$$
 \ell\nmid A-R,\qquad \nu_\ell(B-R)=w
$$
respectively. Use the standard nonnegative representatives. The law of the ordered pair $(A,B)$ given $w$ is uniform on pairs distinct modulo $\ell$ and independent of $X$. Indeed all admissible triples $(A,B,R)$ have equal weights at fixed $w$. Given any such pair, the eligible $R$ are exactly $B-\ell^w t_0$ with $t_0$ running through the units modulo $\ell^{J-w}$. Thus $(A,B)$ has the same distribution at every $w$, invariant under interchange. Conditional on $X,A,B,w$, the rational unit
$$
 t=\frac{B-S}{\ell^w(A-S)}
$$
is uniform modulo $\ell^{J-w}$ on units. The induced map $t_0\mapsto t_0/(A-B+\ell^w t_0)$ is a bijection there, by solving for $t_0$. In particular each residue through $U$ digits costs at most twice the reciprocal modulus. The high digits used to lift $R$ to $S$ are immaterial to this conclusion.

The order of sampling also gives
$$
 H(X\mid S,Y_S)=H(X\mid S,Y_S,A,B,w). \tag{3}
$$
Indeed given $S$ the auxiliary random choices depend only on $R=S\bmod\ell^J$. Requiring a high valuation of a shift in one fixed coordinate system would in general lose shift entropy. Here only its coordinates are changed.

### The translated coordinates

Identify a vector with the functional $\mathcal X(x^i)=X_i$ on polynomials of degree at most $k$. Replace the vector by
$$
 Z_i=\mathcal X((x+A)^{k-i}(x+B)^i),\qquad 0\le i\le k.
$$
This is an invertible rational linear change, since dividing a putative linear relation by $(x+A)^k$ would make a polynomial vanish at the nonconstant rational function $(x+B)/(x+A)$. The entries are integers of $O_k(L)$ bits. The input law given $A,B,w$ is uniform on these transformed vectors and does not depend on $w$. Interchanging $A,B$ reverses coordinates exactly. At fixed $S,A,B$ the image $Y_S$ identifies lines with normalized direction
$$
 (1,\ell^w t,\ldots,(\ell^w t)^k),
$$
since evaluation at $-S$ transforms to $(A-S)^{k-i}(B-S)^i$. In particular $Y_S,S,A,B,Z_0$ determine $X$. The sign of $Z_0$ causes no problem since a modulus larger than twice the maximum absolute value distinguishes its values.

## 2. Entropy integral with a split at the middle coordinate

We give the changes to [the arithmetic projection, Sections 1–4](../round18/arithmetic.md). All conditional information below includes $A,B$ and uses the random variables in Section 1. Use the same $n\asymp_k T$ for all pairs, large enough that $\ell^n$ distinguishes $Z_0$. At a uniform $b\in\{0,\ldots,n-1\}$ define
$$
 I_D=-D^{-1}\log_\ell\Pr(Z_0\bmod\ell^{b+D}\mid Z_0\bmod\ell^b,S,Y_S,A,B,w,b)
$$
at the sampled value. The chain rule and (3) give $H(X\mid S,Y_S)=nd\,\mathbb E I_1$. The dyadic averaging argument in Section 2 there gives a **common** pair of scales $T^{3/4}\le D\le T^{7/8}$, $h=o(D)$ growing to infinity with $\mathbb E|I_D-I_h|=o(1)$ and $\mathbb E I_D=\mathbb E I_1+o(1)$. Apply it to the joint expectation including the poles. The uniform digit alphabet tail and the telescoping second moments are unchanged.

For fixed $A,B$ and realized vector $z$ use the function $R_z(v)$ from that proof, the negative base-$\ell$ log probability of the coordinate residues of $z$ at precisions $\max(0,\lfloor v_i\rfloor)$ under the uniform input law given the poles alone. Thus $0\le R_z\le T$. With $v_i=b+iw$, for each adjacent pair $P$ we have, outside an event of probability $o(1)$, whenever $I_D\ge\epsilon$,
$$
 \big(R_Z(v+D\mathbf1_P)-R_Z(v)\big)/D\ge1+I_D-\epsilon. \tag{4}
$$
Indeed in the conditional resampling argument there two points on the same line agreeing in the first $b$ digits of $Z_0$ agree in all coarse residues. Their displacement on the two refined coordinates after division by the corresponding powers of $\ell$ is $(\alpha t^i,\alpha t^{i+1})$ modulo $\ell^D$, with $\alpha=(Z'_0-Z_0)/\ell^b$. When $\nu_\ell(\alpha)<h$, the ratio determines $t\bmod\ell^{D-h}$ at cost at most $2\ell^{h-D}$ by the sampling law. Given $S$, either coordinate determines $\alpha\bmod\ell^D$. Thus in a bin $I_D\ge a$, the second sample costs at most $\ell^{-aD}$ for the prescribed digits when it too lies in that bin. There are at most $\ell^{(1+a-\epsilon/2)D}$ refined cells with the offending low information increment. The event of agreement through $b+h$ on $I_h\ge\epsilon/2$ costs at most $\ell^{-\epsilon h/2}$. Conditional resampling and the finite subdivision of $[\epsilon,2]$ as in the cited proof establish (4).

Smooth $R_z$ as in Sections 3–4 there, with i.i.d. coordinate translations on scale $T^{2/3}$ and the extra common uniform translation in $[0,D]$. Write $F$ for this twice-smoothed function and $F_i,F_{ij}$ for derivatives. For the uniform real point $(b',w')$ obtained by adding independent uniform fractional parts to $(b,w)$, the comparison in that proof gives
$$
 \sum_{i\in P} F_i((b'+jw')_{j=0}^k)\ge1+I_D-2\epsilon
 \tag{5}
$$
on the same event up to probability $o(1)$. For specificity, the mixed positive derivative estimate $\mathbb E(F_{ij})_+=O(T^{-4/3})$ for $i\ne j$ holds conditional on each pole pair, using the same conditional rectangular probability inequality. Integrating $\partial_w\sum i F_i=\partial_b\sum i^2F_i-\sum_{i<j}(j-i)^2F_{ij}$ on $\mathbb R\times[1,W+1]$ gives expected integrals of $|F_{ij}|$ of order $O_k(T)$, also after any fixed translations of size $O_k(T)$ and with the first smoothing alone. The residue bit bounds restrict the active range of $b$ to length $O_k(T)$. Consequently replacing the two cells in (4) by their first smoothing costs $O_k((T^{2/3}+1)/D)$ in mean, and extending the shared translation from the pair to all indices in the derivative integral costs $O_k(D/T)$. These are the only estimates needed for (5).

Set $g_i=0$ for $i<k/2$, $g_i=1$ for $i>k/2$, and $g_i=1/2$ at equality. In real coordinates $v_i=b+iw$, define
$$
 P(w)=\int_{\mathbb R}(T-F)\sum_i g_iF_i\,db.
$$
Differentiation and integration by parts in $b$ give
$$
 P'(w)=\int_{\mathbb R}\sum_{i<j}(j-i)(g_j-g_i)
   \big(F_iF_j-(T-F)F_{ij}\big)\,db. \tag{6}
$$
In fact the derivative of $\sum g_i F_i$ in $w$ differs from the derivative of $\sum i g_i F_i$ in $b$ by $-\sum_{i<j}(j-i)(g_j-g_i)F_{ij}$. All weights are nonnegative. Integrate on **$[0,W+1]$**, covering the sampled interval. The mixed positive derivatives cost $O_k(T^3/T^{4/3})=o(T^2)$ including the factor $T-F$.

Write $T_0=\log_\ell|\operatorname{supp} X|$ after retention. For each vector and pair, $0\le P(w)\le TT_0-T_0^2/2$ since $\sum_iF_i=F_b$ and $F$ increases from zero to $T_0$. At $w=0$, interchanging the poles reverses the derivatives at equal coordinate precisions. The two $P(0)$ values sum to $TT_0-T_0^2/2$ since $g_i+g_{k-i}=1$ and smoothing preserves reversal. Averaging over the symmetric pair law therefore bounds $\mathbb E(P(W+1)-P(0))$ by $T^2/4$. The integral of the weighted products in (6), in expectation, is at most $T^2/4+o(T^2)$.

Put $m=\lfloor(k+1)/4\rfloor$. Use the $m$ left pairs $\{2r,2r+1\}$ and $m$ right pairs $\{k-2s-1,k-2s\}$, $0\le r,s<m$. Each left-right comparison has $g_j-g_i=1$ and gap at least $k-2s-2r-2$. These minimum gaps sum to $D_* =m^2(k-2m)$. By (5), the integrated products hence give
$$
 4D_*\,\mathbb E I_D\le T^2/(4nW)+o(1),
$$
using $(1+x)^2\ge4x$, the bounded second moment of $I_D$, and sending $\epsilon$ to zero after $L\to\infty$. Multiplying by $nd$ proves (2), because
$$
 \frac{k^3}{16D_*}\le \frac{2}{(1-2/k)^2(1+2/k)}<2.04\qquad(k\ge130)
$$
by monotonicity of $m^2(k-2m)$ up to $k/3$ and $m\ge(k-2)/4$.

## 3. Keeping the new entropy through the descent

Use [the starting records](shifts.md#3-accumulating-the-estimates) at a sufficiently large fixed $K_0>129$. By that argument log counts are at most $(40/57+\epsilon)L$, log cardinality at least $(1-\epsilon)L$, and log degree at most $3L/K_0^{3/2}$. Here $\epsilon>0$ can be arbitrarily small by picking $K_0$ sufficiently large and then $L$ large enough. Thin to at most $2^L$ records. Use one word per normalized class.

For $k=K_0,\ldots,130$ put
$$
 a=7/2,\quad C=2.04,\quad d_0=a-C/a,\quad
 v_k=a/k^{3/2},\qquad u_k=1+2d_0/\sqrt{k}.
$$
Use the centered vectors and [position lemma](shifts.md#1-position-before-mass) with $M_k=\lceil2^{v_kL}\rceil$. That lemma applies since $3< a(k-2)/(k-1)$ on the first step, and on later steps $(k+1)^3(k-2)^2>k^3(k-1)^2$ gives the margin for the preceding degree. Bit bounds hold for fixed orders. Exclude the single forbidden residues at the primes of the variance determinant outside the count as in [the shift sieve](shifts.md#2-a-many-shift-entropy-bound). The centered coordinates identify exact outputs along precisely the moment directions of Section 1. Thus if the current log cardinality is at most $u_kL$, the log cardinality can increase by at least
$$
 \left(a-\frac{C}{a}u_k^2\right)k^{-3/2}L-o(L) \tag{7}
$$
while log count increases by at most $v_kL+O(1)$ and log degree becomes at most $v_kL+O(1)$. Indeed use $H(S,Y_S)=H(X)+H(S\mid X)-H(X\mid S,Y_S)$ and lose at most one extra bit by position recovery. The allowed shifts ensure the positive unit records required for the next step.

Thin each output to the guaranteed size if necessary. The leading gain in (7) is at most $d_0 k^{-3/2}$ times $L$. Since $\sum_{j>k}j^{-3/2}\le2/\sqrt k$, the cardinality caps $u_kL$ are consistent throughout, with slack at each fixed order. Only finitely many $o(L)$ terms are summed for fixed $K_0$. At $K=129$, putting $r=11.35<\sqrt K$, the three budgets up to arbitrarily small slack are
$$
 \frac{\log\max b}L\le\frac{40}{57}+\frac{2a}r<1.3185,\qquad
 \frac{\log\max\deg P}L\le\frac a{r^3}<0.002394,
$$
$$
 \frac{\log\sum 1/b}L\ge 1-\frac{40}{57}
 -\frac Ca\left(\frac2r+\frac{4d_0}{r^2}+\frac{8d_0^2}{3r^3}\right)>0.1336.
$$
For the last bound subtract the actual summed log count budget before rounding and use the integral from $K$ to infinity of $(1+2d_0/\sqrt x)^2x^{-3/2}$.

## 4. Final passage to primes

Use [the same block inverse, unit sieve and determinant comparison](shifts.md#4-recovering-the-final-coefficients) with $k=129$ and the two rounded starting budgets above. For $n=\lfloor(k-1)/2\rfloor$, $q=k-n$ use
$$
 v=\max\big((k-2n+1)F/(k-2n),(B+kF)/(q+1)\big),\qquad
 (k,B,F)\gets(q,B+nv,v).
$$
The [exact budget check](lower_new.py) gives both final order-two budgets below $A=237.7$ and log reciprocal mass above $sL=0.1336L$, even after allowing the fixed number of sublinear losses. Thin to mass in $[2^{sL},2^{sL}+1]$ and put $y=2^{476L}$. We have $2A+2s<476$. Thus each progression of count modulus $b\le2^{AL}$ supplies $\gg y/(b\log y)$ prime lifts by the [uniform estimate](transfer.md#2-distribution-of-the-auxiliary). As before, the starting derivative is at most $2^{2AL}$, the forbidden primes of the determinant cost $O(1)$ per record and repeated hits have total mass $O(2^{(2A+2s-476)L})=o(1)$. Consequently (1) follows from $0.0002805<s/476$ by taking the free parameter $L=(\log y)/476$. Finally $4\cdot0.000070<0.0002805$.

[Checks](lower_new.txt) cover rational margins, finite instances of the coordinate identities and the two conditional sampling laws. Run **python3 -B lower_new.py**. They do not validate the asymptotic proof. The main points for separate review are the averaging at $w=0$ in Section 2, the use of the original input law for smoothing and the inherited high-order entropy input. No lower exponent approaching one is obtained.

## 5. A stronger argument using all prefixes of a random residue

The preceding numerical estimate can be replaced by a stronger one if we retain the line direction across the different depths in the auxiliary randomization. The following argument uses Section 1 and the local estimate (5) only. It does not use the integrated endpoint bound (6) or the inverse blocks of Section 4.

**Proposed zero-loss threshold.** Keep any fixed $k\ge3$ and fixed $u,v>0$ satisfying
$$
 v\lfloor k^2/4\rfloor>u . \tag{7a}
$$
Under the same size, exclusion and line hypotheses, the sampling of Section 1 satisfies
$$
 H(X\mid S,Y_S)=o(L),\qquad H(S\mid X)\ge vL-o(L). \tag{8}
$$
Indeed (4) and (5) are valid for every fixed $k\ge3$. Their proofs, including the estimate of the integrals of $|F_{ij}|$, only need fixed dimension. The numerical cutoff $130$ was used for the last inequality following (6).

### A single event across all scales

Suppose along a sequence the conditional entropy in (8) is at least $\delta L$ for fixed $\delta>0$. Then $\mathbb E I_D$ is bounded below by a positive constant, since $nd=O_k(L)$, and $I_D$ has bounded second moment. Choose $\epsilon>0$ small so that $E=\{I_D\ge\epsilon\}$ has probability at least a fixed $\beta>0$ along this sequence. The averaging scale $D$ may vary with $L$, but is fixed before the experiment at each $L$.

Crucially, $E$ is an event of $X,S,b$ alone. Given $Y_S,S$, the vector $X$ belongs to one line and for any two points there,
$$
 Z'_0-Z_0=(A-S)^k(X'_0-X_0).
$$
The multiplier is a unit at $\ell$. Thus agreement of $Z_0$ to any specified number of digits is exactly agreement of $X_0$ to that precision. In the conditional information the numerator and denominator probabilities of these cells, at depths $b+D$ and $b$, may therefore both be computed with $X_0$ in the original conditional law given $S,Y_S$. This uses independence (3) given $S$ and the fact that $Y_S$ is determined by $X,S$. In particular the poles and $w$ cannot change whether $E$ occurs.

For each fixed $X,b$ let $f(r)=\Pr(E\mid X,b,R=r)$ for the original sampling of the legal lift of $r$. For $B$ uniform modulo $\ell^J$ write
$$
 g_j(B)=\frac{1}{\ell^{J-j}}
    \sum_{r\equiv B\bmod\ell^j} f(r),\qquad 1\le j\le W,
$$
summing over residues modulo $\ell^J$. Conditional on $X,b$ the pole $B$ is uniform. For any $\zeta>0$,
$$
 \mathbb E_B\big[f(B)\mathbf 1_{\{\min_{1\le j\le W}g_j(B)<\zeta\}}\big]\le\zeta.
$$
Partition the event by the first bad digit depth and the corresponding residue prefix. These cells are disjoint and each average of $f$ is smaller than $\zeta$. Since $\mathbb E_{X,b,B}f(B)=\Pr(E)\ge\beta$ and $0\le f\le1$, taking $\zeta=\beta/2$ gives
$$
 \Pr_{X,b,A,B}\big(g_j(B)\ge\zeta\text{ for every }1\le j\le W\big)\ge\beta/2 . \tag{9}
$$
Call this event $G$. It is independent of $w$ in the sense that the joint law of $X,b,A,B$ is the same for each $w$.

On $G$ and conditional on $X,b,A,B,w$, the probability of $E$ is at least $\zeta-1/\ell$. Indeed $R$ is uniform on the shell $\nu_\ell(B-R)=w$. The law of $S$ given $X,R$ is unchanged by the auxiliary choices. The shell average differs from $g_w(B)$ by at most $1/\ell$, since just one subcell of relative mass $1/\ell$ has been removed.

### Occupying a full segment

For given $X,b,A,B,w$ and the two independent uniform fractional parts $\xi,\eta\in[0,1)$, the left sides of (5) at $b'=b+\xi$, $w'=w+\eta$ are deterministic. This uses smoothing under the original input law for the given poles, which is the same at all $w$. Let $F_{\rm bad}$ be the event that some pair has that left side below $1-\epsilon$. By (5) we have $\Pr(F_{\rm bad}\cap E)=o(1)$. Conditioning as above and including the independent fractional parts,
$$
 (\zeta-1/\ell)\Pr(F_{\rm bad}\cap G)
 \le\Pr(F_{\rm bad}\cap E)=o(1).
$$
Consequently there is a fixed choice of $X,b,A,B,\xi$ in $G$ for which (5) with right side replaced by $1-\epsilon$ holds simultaneously for all consecutive pairs over a subset of $w'\in[1,W+1]$ of length $(1-o(1))W$. This follows by averaging, using (9) and uniformity of $w,\eta$ conditional on the fixed variables. The subset may depend on this choice.

Use disjoint pairs $(k-1,k),(k-3,k-2),\ldots$ down to the last nonnegative index. The sum of their smaller indices is $\lfloor k^2/4\rfloor$. On this subset, monotonicity gives
$$
 \frac{d}{dw'}F((b+\xi+iw')_{i=0}^k)
 =\sum_i i F_i\ \ge\ (1-\epsilon)\lfloor k^2/4\rfloor .
$$
On the complement this derivative is nonnegative. Since $0\le F\le T$, integration gives $T\ge(1-o(1))W(1-\epsilon)\lfloor k^2/4\rfloor$. But $T/W\to u/v$. We could choose $\epsilon$ sufficiently small at the start to contradict (7a), proving (8).

## 6. Projection with no exponential loss all the way to order two

Use the same inputs at large fixed $K_0$ as in Section 3. For $k=K_0,\ldots,3$ let
$$
 u_{K_0}=1,\quad m_k=\lfloor k^2/4\rfloor,\quad
 v_k=\frac{1.001\,u_k}{m_k}+4 K_0^{-1/6} k^{-4/3},\qquad
 u_{k-1}=u_k+v_k .
$$
Log count ratios and new log degrees have upper bounds $v_kL+O_k(1)$. The first degree margin for [position recovery](shifts.md#1-position-before-mass) holds since $v_{K_0}>4/K_0^{3/2}$ while the initial log degree is at most $3L/K_0^{3/2}$, for sufficiently large fixed $K_0$. For subsequent steps $v_k>(k-1)v_{k+1}/(k-2)$ follows as follows.

* The first summands obey the strict inequality by $m_{k+1}/m_k\ge(k-1)/(k-2)$ for $k\ge3$, checked by parity, and $u_k/u_{k+1}\ge1+1.001/m_{k+1}$.
* For $k\ge8$ the extra summands obey the inequality by $(1+1/k)^{4/3}>1+4/(3k)\ge1+1/(k-2)$. At the finitely many smaller $k$ the extra summands tend to zero as $K_0$ grows while the first summands have fixed positive slack.

The application to centered shifts in Section 3 now uses (8) at every step. The input log cardinality cap is $u_kL$, and we may thin to the next cap $u_{k-1}L$ after taking the output. Each step gains $v_kL-o(L)$ bits in log cardinality while paying at most $v_kL+O_k(1)$ in the log of the largest count. Thus at order two the log reciprocal mass is at least $(1-40/57-2\epsilon)L-o(L)$ and log count at most $(40/57+\epsilon+u_2-1)L+o(L)$, with the initial $\epsilon$ arbitrarily small and $K_0$ then fixed. The log degree is bounded by $(v_3+o(1))L$, no larger than the same count budget.

For the numerical estimate, the product $\prod_{k\ge3}(1+1.001/m_k)$ is below $4.470$ by the [rational calculation](lower_new.py) through 1,000. The omitted product is at most $1/(1-4.004/999)$ by $1/m_k\le4/(k-1)^2$ and the integral bound. The additive terms in the recurrence contribute $O(K_0^{-1/6})$ after multiplication by the same bounded product. Consequently the log count and degree budgets at order two are below $AL$ with $A=4.19$ and the log reciprocal mass exceeds $sL$ with $s=0.298$.

Thin to mass $S\in[2^{sL},2^{sL}+1]$ and pass to primes at $y=2^{8.7L}$ as in Section 4. We only need the duplicate mass to be negligible **relative** to $S/\log y$. Indeed its bound divided by $S/\log y$ is $O(L2^{(2A+s-8.7)L})=o(1)$, and $2A<8.7$ suffices for uniform prime placement and legal shifts. We obtain the stronger proposed bound
$$
 \boxed{\displaystyle\sum_{y<p\le 2y,\ p\ {\rm prime}}\frac{|S_p|}p
 \ge y^{0.0341}}
$$
for every sufficiently large real $y$, since $0.0341<s/8.7$. The [transfer](transfer.md) then permits **$c=0.0085$** since $4c<0.0341$.

This second argument avoids simultaneous inverse blocks. The new issue to audit is the common event over the random residue filtration in Section 5. [The calculations](lower_new.txt) test the finite conditional laws and stopping inequality and certify the numerical slack. They do not certify the entropy argument. Even this stronger estimate leaves the exponent-one question open.

## 7. Using every pair of coordinates

**Strongest proposed bound.** The arguments in Sections 5 and 6 work with
$$
 m_k=k(k+1)/4\qquad(k\ge3)
$$
in place of $\lfloor k^2/4\rfloor$. The gain matters most in the last few steps.

First use **any** two distinct coordinates $i<j$ for (4). The refined displacement is now $(\alpha t^i,\alpha t^j)$. After dividing out the common power of $\ell$, taking the ratio determines $t^{j-i}$ modulo $\ell^{D-h}$. For large $L$, $\ell>k$ and $t$ is a unit. There are at most $j-i$ roots at the first digit. Each has at most one extension at each successive digit since $(j-i)t^{j-i-1}$ is invertible modulo $\ell$, as seen by a first-order binomial expansion. The shift probability bound is therefore $2k\ell^{h-D}$, still sufficient for the same estimate. Given $S$ we again know $t$ itself, so either coordinate determines $\alpha\bmod\ell^D$. The smoothing estimates for (5) apply to arbitrary distinct indices, since the integrated mixed derivative estimate uses $(i-j)^2\ge1$. The union over all pairs has fixed size as $L\to\infty$.

On the segment in Section 5 outside the negligible set we now have $F_i+F_j\ge1-\epsilon$ for all $i<j$. Put $a_i=F_i/(1-\epsilon)$. If every $a_i\ge1/2$ then $\sum i a_i\ge k(k+1)/4$. Otherwise one $a_i<1/2$ and all other $a_j\ge1-a_i$. The weight of the other indices $\sum_{j\ne i}j=k(k+1)/2-i$ is at least $i$ since $k\ge3$. Hence
$$
 \sum_{j=0}^k j a_j\ge i a_i+(k(k+1)/2-i)(1-a_i)\ge k(k+1)/4 .
$$
Integration as before proves (8) whenever $v m_k>u$ with the new $m_k$.

Use precisely the Section 6 schedule with this new $m_k$. The main summands of $v_k,v_{k+1}$ have ratio at least
$$
 \frac{m_{k+1}+1.001}{m_k}
 =\frac{k+2}{k}+\frac{4.004}{k(k+1)}
 >\frac{k-1}{k-2}.
$$
For $k=3$ one needs the term $4.004/(k(k+1))$ including the strict margin. For $k\ge4$ already $(k+2)/k\ge(k-1)/(k-2)$. The argument for the extra summands is unchanged. The [rational calculation](lower_new.py) gives $\prod_{k\ge3}(1+1.001/m_k)<3.495$, using the tail sum $\sum_{k>1000}4.004/(k(k+1))=4.004/1001$. Thus order two has log count and degree strictly below $3.2L$ and log reciprocal mass above $0.298L$. Here $40/57+3.495-1<3.2$ leaves room for the initial slack and the vanishing contribution of the extra summands.

Take $A=3.2$, $s=0.298$ and $y=2^{6.7L}$. Since $2A+s=6.698<6.7$, the same relative duplicate estimate in Section 6 and the same prime placement theorem give
$$
 \boxed{\displaystyle\sum_{y<p\le2y,\ p\ {\rm prime}}\frac{|S_p|}{p}\ge y^{0.04445}}
$$
eventually, since $0.04445<0.298/6.7$. The proposed typical coefficient is now **$c=0.0111$**, with $4c=0.0444<0.04445$. This bound still requires the inherited inputs and the new projection argument, and remains a draft for independent review.
