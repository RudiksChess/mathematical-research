# How a fixed number of coefficients tests an analytic difference

**Rudik Rompich · Round seventeen · proof draft for review**

This note handles the portion of two paths **after** their last differing letter. A shared sequence of ordinary letters with small shifts moves the saddle strictly to the right of the critical point of the regular letters. A further shared sequence of very large ordinary shifts is allowed for coprimality. The proof gives a necessary analytic identity for a sequence of collisions whose tested orders tend to infinity.

## 1. Statement

Put $z=(1-u)^{-1}$, $K=z-1+z^{-1}=1+u^2z$. Write a regular letter and its action as
$$
 A=z^{s+1}K^e R_A,\qquad W=A/u,\qquad T_A F=(AF-A(0)F(0))/u .
$$
The letters come from a fixed finite alphabet. The optional side factor $R_A$ is a product of the [side polynomials](../round11/survival.md) $z^2+\cdots+z^{j+1}$, including the empty product. An ordinary letter in the last two stages always has empty side factor and $e=0$. The series acted on is $F=P/z$ in terms of the original count polynomial. In particular $F(0)$ is the count. We allow signed input series.

Consider the following consecutive operations, all depending on $n\to\infty$.

1. Begin with $f_n$ analytic and uniformly bounded on a disk of radius $R<1$, converging locally uniformly there to $f$.
2. Apply $m\asymp n$ regular letters $A_1,\ldots,A_m$. For every fixed $i$ the letter $A_i$ eventually stabilizes.
3. Append $q\asymp n$ ordinary letters $B_1,\ldots,B_q$ with shifts zero or two, in arbitrary order. Write $V_j=B_j/u$.
4. Optionally append $a$ ordinary letters with shifts at least $M$, with $M/(1+a)^2\to\infty$. This includes $a=\lceil n^{1/4}\rceil$ and the large shifts used for [restoration](../round11/sieve.md#4-restoration-lemma).

Define
$$
 \mathcal W_n=\prod_{i=1}^m W_i\prod_{j=1}^q V_j,\qquad
 \partial=u\frac{d}{du}.
$$
Suppose the positive saddle $r_n$ of this product, defined by $\partial\log\mathcal W_n(r_n)=0$, satisfies
$$
 r_n\to r,\qquad 0<u_*<r<\min(R,1/4).
$$
The saddle is unique because each $\partial^2\log A$ on the positive interval is a strictly positive variance. We assume a uniform gap for the regular prefixes, with fixed $C,c>0$,
$$
 \prod_{i=1}^t \frac{W_i(u_*)}{W_i(r_n)}
 \le C e^{-ct}\qquad (0\le t\le m). \tag{1}
$$
For example, let $\bar W=z^{1+\bar s}K^{\bar e}\prod_j(z^2+\cdots+z^{j+1})^{\bar m_j}/u$ have its minimum at $u_*$. If the sums of shifts, modes and side multiplicities in each prefix differ from $t\bar s,t\bar e,t\bar m_j$ by at most $\eta t+C_0$, the logarithm of the left side is
$$
 t\log(\bar W(u_*)/\bar W(r_n))+O(\eta t+C_0).
$$
Thus any fixed strict saddle gap in a compact subinterval gives (1) by taking $\eta$ sufficiently small.

**Claim.** If the terminal series vanishes through orders tending to infinity at $u=0$, then on a complex neighborhood of $r$ we have
$$
 f(u)=\sum_{i=0}^\infty
 \frac{A_{i+1}(0)h_i}{u\prod_{\nu=1}^{i+1}W_\nu(u)},\qquad
 h_i=(T_{A_i}\cdots T_{A_1} f)(0),\quad h_0=f(0). \tag{2}
$$
The letters on the right are the stabilized ones. The convergence is locally uniform there. In an application where every limit violates (2), this rules out unbounded orders of exact agreement by compactness. A scalar normalization of the signed input does not affect the vanishing assumption.

## 2. The forward amplitude and the large arcs

Let $G_n$ be the series just after the regular letters. Put $h_{i,n}=(T_{A_i}\cdots T_{A_1} f_n)(0)$ including $i=0$. Iteration gives
$$
 G_n=\left(\prod_{i=1}^m W_i\right)D_n,\qquad
 D_n=f_n-\sum_{i=0}^{m-1}
 \frac{A_{i+1}(0)h_{i,n}}{u\prod_{\nu=1}^{i+1}W_\nu}. \tag{3}
$$
The sum of absolute coefficients of $f_n$ weighted by $u_*^j$ is uniformly bounded by Cauchy's estimate at a slightly larger radius. One operation increases this norm by at most $W_i(u_*)$, since it removes the constant of the product and divides by $u$. Thus
$$
 |h_{i,n}|\le C_1\prod_{\nu=1}^i W_\nu(u_*).
$$
In a sufficiently small fixed complex neighborhood of $r$, (1) continues to hold in absolute value with a smaller $c$, by the bounded logarithmic derivatives of the finite alphabet. This proves uniform geometric convergence of the tails in (3). Each fixed coefficient $h_{i,n}$ converges to $h_i$. Hence $D_n$ converges locally uniformly to the difference $D$ of the two sides of (2).

For any fixed $\theta_0>0$ there is $c_1>0$ with
$$
 |G_n(r_n e^{i\theta})|
 \le O(e^{-c_1 m})\prod_{i=1}^m W_i(r_n)
 \qquad(\theta_0\le|\theta|\le\pi). \tag{4}
$$
Indeed each $|W_i(r_ne^{i\theta})|/W_i(r_n)$ is at most some $\rho<1$ by the positive constant and linear terms of $A_i$. Expand (3) before estimating to use only products, so zeros of letters cause no issue. The bound after division by the product at $r_n$ is a constant times $\rho^m+\sum_{i<m} e^{-ci}\rho^{m-i-1}$.

## 3. Removing the very large shifts in the test rows

Test a series $G$ by a row $\Lambda(u)=\sum_{j\ge0}b_j u^{-j}$ with finite support, meaning $[u^0]\Lambda G$. Pulling a row backwards across a letter $A$ sends it to
$$
 \Pi_{\le0}\left((A/u)\Lambda\right),
$$
where $\Pi_{\le0}$ keeps the nonpositive powers. This follows directly by subtracting the value at zero in $T_A$. In particular the matrix of a reversed ordinary step of shift $s$, with row index $i$ and column index $j$, is
$$
 L_s(i,j)=[u^{i+1-j}]z^{s+1},\qquad i,j\ge0. \tag{5}
$$

Fix an integer $k\ge0$. Pull the $k+1$ rows $1,u^{-1},\ldots,u^{-k}$ back through just the final $a$ steps. For all large $n$ their span has a basis
$$
 \Lambda_{\ell,0}=u^{-\ell}+\sum_{j>k} b_{\ell j}u^{-j},
 \quad 0\le\ell\le k,\qquad
 |b_{\ell j}|\le 2\left(\frac{(k+1)(a+1)}{M}\right)^{j-\ell}. \tag{6}
$$
For $a=0$ use the original rows.

Here are details of the minor comparison proving (6). In (5) start with the row positions increased by one and take $S=s+1$ layers of the matrix $\mathbf1_{v\le w}$ from position $w$ to position $v$. This gives (5) since the layers count weak compositions of a downward displacement. On increasing tuples a layer minor equals one exactly when
$$
 v_0\le w_0<v_1\le w_1<\cdots<v_k\le w_k
$$
and zero otherwise, as seen by subtracting consecutive rows. Thus every minor is nonnegative. By Cauchy–Binet a minor counts the sequences of such interlacing layers. All row supports here are finite.

At the **first** of the $a$ steps in chronological order, fix an increasing row tuple $I=(i_0,\ldots,i_k)$ supplied by the other reversed steps. In particular $i_k\le k+a-1$. Let $J_*=(0,\ldots,k)$ and let $J$ be any increasing column tuple. Set
$$
 N=\sum_{l=0}^k(i_l+1-l)\le(k+1)(a+1),\qquad
 b=\sum_{l=0}^k(J_l-l).
$$
Write $F_J$ for the number of sequences of unit downward moves from $I+\mathbf1$ to $J$ preserving strict increase. For a nonzero minor there are $N-b$ moves. Serialize each interlacing layer by decreasing entries in increasing index order, keeping all moves from that layer at the same time. This injects the layer sequences into unit-move sequences with nondecreasing times. Conversely every sequence with strictly increasing times gives valid layers. Moreover $F_J\le F_{J_*}$ by extending to $J_*$ with a fixed legal ending, and $F_{J_*}>0$. Hence for $b>0$ the ratio of the minor at $J$ to the one at $J_*$ is at most
$$
 \frac{\binom{S+N-b-1}{N-b}}{\binom{S}{N}}
 \le e^{O(N^2/S)}(N/S)^b
 \le 2(N/M)^b
$$
for all large $n$, interpreting an impossible numerator as zero. The bound follows by factoring the falling and rising products around $S$. The denominator minor is positive.

Cauchy–Binet propagates the same upper bound with $N$ replaced by $(k+1)(a+1)$ to the whole reversed sequence, since the other minors are nonnegative and the principal minors are positive. Invert the first $k+1$ columns of the resulting row array to make them the identity. Each entry beyond them is, up to sign, the minor ratio with column $\ell$ replaced by $j$, so $b=j-\ell$. This proves (6). In particular on each fixed circle of positive radius the absolute coefficient norm of the difference from $u^{-\ell}$ tends to zero.

## 4. Independent tests at the saddle

Pull the basis (6) back through the $q$ small ordinary steps, writing their letters in reverse order as $\widehat B_1,\ldots,\widehat B_q$ and $\widehat V_j=\widehat B_j/u$. Put
$$
 \Lambda_{\ell,t}=\Pi_{\le0}(\widehat V_t\Lambda_{\ell,t-1}),\qquad
 \Omega_{\ell,t}=\frac{\Lambda_{\ell,t}}{\prod_{j=1}^t\widehat V_j}.
$$
For fixed $k$ we need two properties of this family.

* The $\Omega_{\ell,q}$ are uniformly bounded on a fixed complex neighborhood of $r$.
* The matrix $(\partial^v\Omega_{\ell,q}(r_n))_{0\le\ell,v\le k}$ has inverse bounded independently of $n$ for all large $n$.

For the first assertion take $r<b<1/4$. The absolute Laurent coefficient norm at $b$ of $\Lambda_{\ell,0}$ is bounded by (6). At step $t$ the discarded positive powers form a series of absolute norm at most $C_k\prod_{j\le t}\widehat V_j(b)$. On a neighborhood of $r$ each $|\widehat V_j(u)|$ is strictly larger than $\widehat V_j(b)$ by a uniform factor. Indeed $z^{s+1}/u$ is strictly decreasing up to $1/(s+2)$ for $s=0,2$. The successive differences of the normalized rows are thus bounded by a summable geometric progression. This proves the assertion. By the same argument, replacing the initial rows in (6) by $u^{-\ell}$ changes the normalized rows by $o(1)$ there, including every fixed derivative on a smaller neighborhood. On the whole circle $|u|=r_n$ the original unnormalized rows satisfy
$$
 |\Lambda_{\ell,q}(u)|\le C_k\prod_{j=1}^q V_j(r_n) \tag{7}
$$
by absolute coefficient norms.

It remains to prove uniform invertibility for initial rows $u^{-\ell}$. Set $x=r_n$ for this part. A reversed letter with $\widehat B=z^{s+1}$ gives the integer transition
$$
 P(i,j)=\frac{[u^{i+1-j}]\widehat B\ x^{i+1-j}}{\widehat B(x)}.
$$
This is the law of a move by $1-L$ with $L$ the sum of $s+1$ independent geometric variables on $\{0,1,\ldots\}$ of probabilities $(1-x)x^l$. The moves have uniformly positive mean because $x$ stays in a compact subset of $(0,1/4)$. The matrices have nonnegative minors on increasing integer tuples, by the layer argument of Section 3 and positive row and column rescaling. The same layer proof works on the integers since every matrix entry only uses positions between fixed endpoints. On nonnegative positions the transition is (5) conjugated by the weights $x^{-j}$ and divided by $\widehat V(x)$, with killing of moves below zero.

For an increasing integer tuple $I=(i_0,\ldots,i_k)$ set $\Delta(I)=\prod_{l<h}(i_h-i_l)$. Each such transition satisfies
$$
 \sum_J \det(P(I,J))\,\Delta(J)=\Delta(I), \tag{8}
$$
the sum over all increasing integer tuples. By Cauchy–Binet the left side is the determinant of the expected powers through degree $k$ of the next position. In each column these are evaluations of a monic polynomial of the corresponding degree, since the step law is translation invariant. This gives (8). All sums converge absolutely by geometric tails.

Thus $\det(P(I,J))\Delta(J)/\Delta(I)$ is itself a transition law on tuples. Starting at $I_*=(0,\ldots,k)$, the probability of staying nonnegative for all $q$ steps under these transitions is bounded below uniformly in $n$. To see this, force the first $L_0$ steps to move all positions up by one, with $L_0$ a sufficiently large fixed integer. Each such minor is triangular with diagonal equal to the no-drop probability, uniformly bounded below, and $\Delta$ is unchanged. If $q<L_0$ stop here. From the resulting shifted tuple, the probability that the first position is negative after a further $t$ steps in the unrestricted chain is at most
$$
 C_k (1+t)^{C_k} e^{-c_2(L_0+t)} .
$$
Indeed Cauchy–Binet composes the tuple transitions into the minor of the unrestricted $t$-step single-position kernel times the Vandermonde ratio. Bound the determinant by the sum of the absolute permutation products, hence by a sum over independent walks. A fixed small exponential tilt of the negative increments bounds the probability that any walk ends below zero by $C_k e^{-c_3(L_0+t)}$, using uniform positive mean and uniform exponential moments. The second moment of the Vandermonde ratio is polynomial in $1+t$, uniformly in $L_0$ by translation invariance and the bounded moments of each step. Cauchy–Schwarz gives the displayed bound. Its sum over $t\ge1$ is less than $1/2$ for sufficiently large $L_0$. This proves the lower bound.

Now the determinant of $(\partial^v\Omega_{\ell,q}(x))_{\ell,v=0}^k$, in absolute value, equals
$$
 x^{-\sum_{\ell=0}^k\ell}\,\Delta(I_*)\,
 \Pr_{I_*}(\text{the tuple stays nonnegative through time }q). \tag{9}
$$
For the derivatives, dividing the rows by the common analytic product $\prod_j\widehat V_j$ multiplies the determinant by that product at $x$ to power $-(k+1)$, by triangularity of the product rule across columns. Before this division, evaluating $\partial^v$ multiplies the coefficient at $u^{-j}$ by $(-j)^v x^{-j}$. The transition rescaling then gives a factor $x^{-\ell}$ in row $\ell$, and Cauchy–Binet with the nonnegative-position kernels gives (9), using (8) at every step. Thus the determinant is bounded away from zero for the original pure rows. The $o(1)$ perturbation from (6) preserves this, and the uniform analytic bounds give the desired inverse bound.

## 5. The saddle comparison

Assume $D$ from (3) is not identically zero near $r$. Let $k$ be its finite order of vanishing at $r$, allowing $k=0$. For sufficiently large $n$ the signed terminal series vanishes through this order. All row combinations of the preceding sections then give zero when applied to $G_n$. By Section 4 we can choose, for each $0\le l\le k$, a combination $\Psi_{l,n}$ of the $\Omega_{\ell,q}$ with uniformly bounded scalar coefficients and
$$
 \Psi_{l,n}(r_ne^{i\theta})=(i\theta)^l+O(|\theta|^{k+1})
$$
uniformly for small real $\theta$. Indeed prescribe the first $k+1$ derivatives in the logarithmic coordinate and use the uniform inverse bound. By coefficient extraction on the circle of radius $r_n$,
$$
 0=\int_{-\theta_0}^{\theta_0}
 \frac{\mathcal W_n(r_ne^{i\theta})}{\mathcal W_n(r_n)}
 D_n(r_ne^{i\theta})\Psi_{l,n}(r_ne^{i\theta})\,d\theta
 +O(e^{-c_4 n}) . \tag{10}
$$
Here $\theta_0>0$ is sufficiently small and fixed. On the rest of the circle we use (4) and (7) directly for the unnormalized functions.

Pass to a subsequence on which $n^{-1}\partial^2\log\mathcal W_n(r_n)\to\sigma^2\in(0,\infty)$. The bounds follow from the fixed alphabet and the strictly positive variances. Taylor expansion of the log at the saddle gives a ratio in (10) bounded by $e^{-c_5 n\theta^2}$ on that short arc, and at $\theta=t/\sqrt n$ it tends to $e^{-\sigma^2t^2/2}$. The remainder in the log is $O(n|\theta|^3)$ uniformly.

We do not require any convergence rate for $D_n$. Set
$$
 b_n=\max_{0\le j\le k} n^{-j/2}|\partial^j D_n(r_n)|/j! .
$$
Then $b_n\gg n^{-k/2}$ by the choice of $k$. After another subsequence,
$$
 b_n^{-1}D_n(r_ne^{it/\sqrt n})\longrightarrow P(it)
$$
with $P$ a nonzero polynomial of degree at most $k$. In fact the first $k+1$ scaled coefficients have maximum magnitude one and the Taylor remainder is $O(|t|^{k+1}/\sqrt n)$. Likewise $n^{l/2}\Psi_{l,n}(r_ne^{it/\sqrt n})\to(it)^l$. These scaled functions are bounded by fixed polynomials in $1+|t|$ throughout the rescaled short arc by their uniform Taylor estimates. Multiply (10) by $n^{(l+1)/2}/b_n$ and use Gaussian domination to obtain
$$
 \int_{\mathbb R}e^{-\sigma^2t^2/2} P(it)(it)^l\,dt=0
 \qquad(0\le l\le k).
$$
A linear combination tests against $\overline{P(it)}$ and forces $P=0$, a contradiction. This proves (2).

## 6. Exact finite checks

Run [order-saddle.py](order-saddle.py) with Python 3.9 or newer to reproduce [the output](order-saddle.txt). It checks 292 minor ratios for large shifts, including a last shift of $10^{60}$. It compares the Wronskian in (9) to direct propagation of the tuple transition laws in 192 cases. Finally it checks 405 terminal coefficients for signed inputs with side products, comparing the unrestricted expansion with its boundary corrections to the recurrence and reversed test rows. All comparisons are exact. The finite tests concern the algebra and do not bound the separating order.
