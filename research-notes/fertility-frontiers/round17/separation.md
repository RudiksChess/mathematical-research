# Detecting the last different letter

**Rudik Rompich · proof draft for review**

This is the complex-variable part of the [fixed-order argument](power.md). The important distinction is between the growth rate before the last difference and the rate for a signed difference travelling through the remaining letters. A seed of size proportional to the length separates these rates. A short ending of small shifts puts the final coefficient integral between them.

## 1. Letters and parameters

Write $z=1/(1-u)$, $K=z-1+z^{-1}=1+u^2z$, $B_l=z^2+\cdots+z^{l+1}$. Take any fixed finite subalphabet of the [side-factor construction](../round10/polynomials.md),
$$
 M_i=z^{s_i}K^{d_i} R_i,\quad R_i=\prod_{2\le l\le24,\ l\ne6}B_l^{m_{il}},
 \quad A_i=zM_i,\qquad W_i=A_i/u .
$$
Here $d=0$ allows $s=0$ or $s\ge2$, and $d=1$ allows $s\ge1$. Side exponents are nonnegative integers. For $F=P/z$ the step is
$$
 T_i F=(A_i F-A_i(0)F(0))/u, \tag{1}
$$
where both evaluations at zero use **$u$**. Write $H=F(0)=P(1)$ with $P$ in $z$. Each $A_i$ has nonnegative Taylor coefficients in $u$ and contains a geometric factor $z$. All states used as individual inputs are polynomials in $z$ with nonnegative coefficients.

Let $p$ be a probability vector on the alphabet with mean shift greater than three. Define
$$
 L(x)=\sum p_i\log W_i(x),\quad \mu_i(x)=xA_i'(x)/A_i(x),\qquad 0<x<1.
$$
The derivative of $L$ with respect to $\log x$ is $\sum p_i\mu_i-1$. Its next derivative is strictly positive by the variance of the series degrees with probabilities proportional to their terms. Hence $L$ has a unique minimum at $u_*\in(0,1/4)$, using the geometric factors at $1/4$.

Use $n$ regular letters. On **every** contiguous interval of length $h$, require each sum of $s,d,m_l$ to differ from $h$ times its mean under $p$ by at most
$$
 \eta h+C. \tag{2}
$$
The positive tolerance $\eta$ can be prescribed arbitrarily small, with $C$ then any fixed constant. We compare pairs with identical totals of these coordinates over the entire list. Require agreement on the first and last $\lceil\delta n\rceil$ regular letters, $0<\delta<1/3$. Before these $n$ letters start at $B_2$, then perform one ordinary shift $a-2$ and lift, where $a/n\to c>0$. Thus
$$
 F_0=\frac{z^a(1+z)-2}{u}.
$$
After the regular letters take a common ending of $\lfloor\epsilon n\rfloor$ ordinary letters with shifts in $\{0,2\}$ and the common large shifts in the [terminal lemma](order-saddle.md).

**Separation claim.** For fixed $p,\delta,c$, choose $\epsilon>0$ sufficiently small, then $\eta>0$ sufficiently small. For every fixed $C$ some **fixed** $k\ge1$ separates all different lists above for all sufficiently large $n$ by the exact coefficients of the terminal $F$ through $u^k$.

## 2. Normalization at the cut

Let $j$ be the last differing position. Products through $j$ are identical as functions, by the total condition. At the real point $x$ defined by
$$
 a x/(1-x)+\sum_{i=1}^j\mu_i(x)=j
$$
use the common scale
$$
 Q=n^{-1/2}z(x)^a\prod_{i=1}^j W_i(x).
$$
The point is unique. Uniformly as $n$ grows and $\eta$ decreases it stays in a compact subinterval of $(0,u_*)$. Indeed $j/n\in[\delta,1]$ and replacing the regular averages by their means incurs $O(\eta+C/j)$ error on compact intervals. The extra seed term divided by $j$ is bounded away from zero at $u_*$. In particular $L(x)\ge L(u_*)+4g$ for some $g>0$ independent of sufficiently small $\eta$. In what follows we can decrease $g$.

For either path, writing $H_t$ for the count after $t$ regular letters, one has
$$
 H_t\ll n^{-1/2}z(x)^a\prod_{i=1}^t W_i(x)\quad(0\le t\le j),
 \qquad H_{j-r}\asymp Q\quad(0\le r\le 5). \tag{3}
$$
All constants may depend on the fixed parameters. For the upper bound drop all subtractions and take the unrestricted coefficient of degree $t$ in $F_0\prod_{i\le t}A_i$. This bounds the result because (1) deletes exactly the negative power. The tilted coefficients of $z^a$ are probabilities
$\binom{a+h-1}h(1-x)^a x^h$.
Their maximum is $O(n^{-1/2})$, and each is $\gg_D n^{-1/2}$ within $D\sqrt n$ of the mean $a x/(1-x)$ for any fixed $D$. Indeed the consecutive ratio is $x(a+h)/(h+1)$ and Stirling's bounds at the mode give order $n^{-1/2}$, with the log ratios in this window $O_D(1/\sqrt n)$. Applying this to the two positive terms in $uF_0$ gives the upper estimate including the bounded factor $1/x$.

For the lower bound sample independent $k_i$ from $A_i$ at $x$ through time $t=j-r$. The necessary seed degree is $h_0=\sum_{i=1}^t(1-k_i)$. A path survives precisely when every suffix sum of $1-k_i$ is nonnegative. Every interval of length $h$ has expected sum at least $\kappa h-O_C(1)$ for some $\kappa>0$, by (2) and $x<u_*$ with a uniform gap. Force the last $D_0$ draws to be zero for a fixed large integer $D_0$. Conditional on these draws, the probability of a negative suffix of length $D_0+l$ is $\ll_C e^{-\theta D_0-\theta\kappa l/2}$, by applying Markov's inequality to the exponential of the negative sum with small fixed $\theta>0$. The log moment generating functions have uniformly bounded second derivatives there. Sum over $l$, making the failure probability below $1/4$. The conditional mean of $h_0$ differs from $a x/(1-x)$ by $O(D_0+1)$ by the defining equation, and its variance is $O(n)$. Thus with conditional probability at least $1/2$ both survival and the required square-root window hold for large fixed $D$. The forced event itself has probability bounded below. The coefficient of $F_0$ at $h_0$ includes that of $z^a$ at $h_0+1$. Undo the tilt to obtain (3).

## 3. A common domain for the past

Use $z$ as complex variable in this section, so $W_i=z^2 M_i/(z-1)$. For $|z|>1$ put
$$
 \mathcal L(z)=\sum p_i\log|W_i(z)|,\qquad r_*=(1-u_*)^{-1}.
$$
On the positive axis $\mathcal L(z)=L(1-1/z)$. For $|z|=r>1$ we have $\mathcal L(z)\le\mathcal L(r)$. Indeed $z^2/(z-1)=z+1+1/(z-1)$ and $z^2 K/(z-1)=z^2+1+1/(z-1)$ have nonnegative Laurent coefficients there, as do the other factors.

Choose a regular value $b$ strictly between $L(u_*)+g$ and $L(u_*)+2g$. In $|z|>r_*$ the level $\mathcal L=b$ is one smooth simple closed curve $\Gamma$ enclosing $|z|\le r_*$. Here are details. The function is harmonic, since all finite zeros and poles are at modulus at most one. Its complex logarithmic derivative is a nonzero rational function, so there are finitely many critical points. The level is compact, separated from $|z|=r_*$, and is a finite disjoint union of simple closed curves by regularity and compactness. Each must enclose the disk by the maximum and minimum principles, and two nested curves are impossible by the same argument on the intervening annulus. Existence follows on the positive axis since $\mathcal L$ tends to infinity. The exterior has $\mathcal L>b$. Write $r_b$ for the positive crossing.

Let $f_n=(F_j-\widetilde F_j)/Q$. Iterate (1). The unrestricted initial terms cancel exactly. Each remaining term from position $i$ in either list is, up to sign,
$$
 \frac{A_i(0)H_{i-1}}{uQ}\prod_{\nu=i+1}^j W_\nu . \tag{4}
$$
On a closed thin collar of $\Gamma$ these terms are $\ll_C\exp(-g(j-i))$ by (2), (3) and the gap at $x$. Indeed the log products differ from length times the corresponding mean by $O(\eta h+C)$ uniformly there, since all log factors are bounded. This proves a uniform bound on the collar and throughout its interior by the maximum principle applied to the polynomials $f_n$ in $z$. The same bound holds on the circle $|z|=r_b$ by the radial inequality and (4), hence on its disk. Pass to a subsequence converging locally uniformly to $f$ on this combined open domain, including a neighborhood of $\Gamma$. In $u$ this includes every closed disk of radius less than $1-1/r_b$.

## 4. The limit remembers the last letter

Pass to a further subsequence fixing the two last letters. The individual polynomials $P_{j-l}/Q$ for $0\le l\le3$ on both paths have locally uniform limits inside $|z|<1$ by (3) and positivity. For $l\ge1$ they also converge uniformly up to the unit circle after extraction. Indeed the mean exponent $P_t'(1)/H_t$ is bounded by $H_{t+1}/H_t$ for $t<j$, since $K'(1)=0$, and (3) bounds the latter for $j-4\le t<j$. Thus the mass above degree $m$ in each normalized parent is $O(1/m)$. For the output at $j$ only interior convergence is needed.

We detail why the limiting parent at $j-1$ has no zero at any of the finitely many roots of unity needed to decode a letter. At each recent step the coefficients of $z^2,z^3$ of $P_t$ both equal $R_t(1)H_{t-1}$ by the monomial formula. Thus $|P_t(\zeta)|/H_t$ is bounded strictly below one for each specified $\zeta\ne1$ on the circle, for $t=j-2,j-1$. To ensure $P_{j-1}(\zeta)\ne0$ in the limit also for doubled steps, we need $|K(\zeta)P_{j-2}(\zeta)|/H_{j-2}$ bounded strictly below one. Write $h=|\zeta-1|$. For $h\le\sqrt2$ this follows since $K(\zeta)=1-h^2$. For $h>\sqrt2$ the [unit-circle bound](../round10/polynomials.md#no-unit-circle-zero) gives
$$
 |K(\zeta)P_t(\zeta)|/H_t\le 3/g_t,\qquad
 g_t=s_t+R_t'(1)/R_t(1)+P_{t-1}'(1)/H_{t-1}.
$$
For completeness, the seed step has input $z^{a-2}B_2$ of mean $a+1/2>3$ and modulus at most its count. The lift gives the bound by $2(h^2-1)/(h g_t)\le3/g_t$. Inductively $g_t>3$ since the output mean is at least $(g_t+3)/2$. This propagates the bound at every step, with the small-$h$ case following from positivity. At $t=j-2$ there is a uniform margin above three because (2) forces a positive shift in a bounded number of preceding steps, and each further step retains at least half the excess. The formula $P_{j-1}=z^2(M_{j-1}P_{j-2}-R_{j-1}(1)H_{j-2})/(z-1)$ and (3) now give the desired nonvanishing.

If $f$ were zero, the two limiting outputs at $j$ would coincide in the disk. Recover $M_j P_{j-1}/Q$ in the limit by adding the coefficient of $z^2$ to $(z-1)P_j/(Qz^2)$. The parent has exact order two at zero and nonzero radial limits at the specified roots. Along a radius to a primitive $l$th root, the vanishing exponent of the recovered product therefore reads the total number of $B_h$ with $l\mid h$, for $l\ne6$. Read these in descending order from 24 to 2 skipping 6. Once these are removed the sixth root detects $d_j$, and the order at zero then gives $s_j$. This forces the last letters equal, a contradiction. In particular $f\ne0$.

## 5. Joining the two analytic expressions

After position $j$ there are $m=n-j\ge\delta n$ common regular letters, followed by the short ending of small ordinary shifts. Let $u_1$ minimize the sum of the log weights of these $m+\lfloor\epsilon n\rfloor$ letters. The derivative at $u_*$ in log coordinates from each small letter is at most $3u_* /(1-u_*)-1<0$. The regular part contributes $O(\eta m+C)$. Uniform positive lower and finite upper bounds on the average second derivative on a compact neighborhood therefore give
$$
 c_1\epsilon\le u_1-u_*\le c_2\epsilon/\delta
$$
for $\epsilon$ small and then $\eta$ small, for all large $n$. Thus $u_1$ stays uniformly below $1/4$ and $1-1/r_b$, and $L(u_1)-L(u_*)$ is bounded away from zero. These choices are compatible with Sections 2–3, whose gaps were fixed first.

Relabel the common regular suffix from 1 to $m$. Pass to a subsequence with all fixed initial segments stabilizing and $u_1\to v$. Use the resulting infinite list and let $h_i$ be the constant term of $T_i\cdots T_1 f$, with $h_0=f(0)$ in $u$. The norm given by the absolute Taylor coefficients weighted at $u_*$ increases by at most $W_i(u_*)$ at each step. Consequently
$$
 |h_i|\ll_C \exp(i(L(u_*)+O(\eta))).
$$
This holds uniformly also before passage to the limit since $f_n$ is bounded on a larger disk. The series
$$
 E(z)=\sum_{i\ge0}\frac{A_{i+1}(0)h_i}{u\prod_{\nu=1}^{i+1} W_\nu(z)}
$$
is analytic on the exterior of $\Gamma$, a collar of it, and a connected neighborhood of the positive segment $[z(v),r_b]$. On compact portions this follows by the strict gap in $\mathcal L$ and (2), choosing $\eta$ small after $\epsilon$. For the whole unbounded exterior first take a fixed large circle beyond which every $|W_i|$ exceeds $\exp(L(u_*)+1)$, since the alphabet is finite, and use compactness on the remaining part. The series tends to zero at infinity by dominated convergence. The segments for all allowed limits $v$ stay a fixed distance from the minimum, so a single choice of $\eta$ suffices.

If $f-E$ vanished as a germ at $z(v)$, analytic continuation along the segment and around the collar would identify $f$ inside $\Gamma$ and $E$ outside as one entire function tending to zero at infinity. Liouville's theorem would contradict Section 4. Thus $f-E$ is a nonzero germ. The [terminal lemma](order-saddle.md) rules out vanishing of an unbounded number of initial coefficients after applying the common ending to $f_n$. If the separation claim failed we could choose pairs with $n\to\infty$ agreeing through orders tending to infinity and make all the extractions above. This contradiction proves the claim. The argument gives no numerical upper bound on $k$.
