# The growth exponent of restricted histories

**Rudik Rompich · proof draft for review**

The path count and the coprime path count have the same exponent. The proof uses a varying evaluation point along each path for the upper bound and the [earlier restoration argument](../round11/sieve.md) for the lower bound. No collision hypothesis enters either estimate.

## 1. Statement

Use the [restricted histories](../round10/testable.md). In the variable $z=(1-u)^{-1}$ let
$$
 K=z-1+z^{-1}=1+u^2z,\qquad
 P\longmapsto z^2\frac{z^sK^dP-P(1)}{z-1}.
$$
The first letter acts on $1$ with $d=0,1$ and $s\ge2+d$. Subsequent letters belong to
$$
 \mathcal A=\{(0,0)\}\cup\{(s,0):s\ge2\}\cup\{(s,1):s\ge1\}.
$$
Write $H=P(1)$ and $D=P'(1)$ in the $z$ variable. Let $R(Y)$ count nonempty histories with $H\le Y$, and $U(Y)$ count the ones with $\gcd(H,D)=1$. Count histories with multiplicity even when two give the same $(H,D\bmod H)$.

For $\sigma>1$ set
$$
 A_{s,d}(u)=z^{s+1}K^d,\qquad w_{s,d}(u)=A_{s,d}(u)/u,\qquad q=(1-u)^\sigma,
$$
$$
 Z_\sigma(u)=\sum_{\mathcal A} w_{s,d}(u)^{-\sigma}
 =[u(1-u)]^\sigma\left(1+\frac{q(q+K^{-\sigma})}{1-q}\right),
 \qquad Q_\sigma=\max_{0<u<1} Z_\sigma(u).
$$
**Theorem.** There is a unique $\alpha>1$ with $Q_\alpha=1$. Then
$$
 R(Y)=Y^{\alpha+o(1)},\qquad U(Y)=Y^{\alpha+o(1)},\qquad
 \frac{147}{128}<\alpha<\frac{263}{229}. \tag{1}
$$
For any starting prefix of count $r$, including the empty one with $r=1$, the number of continuations through count $rX$ is at most $C_\sigma X^\sigma$ for each $\sigma>\alpha$, uniformly in the prefix. The lower bound already holds starting with the ordinary first letter $s=2$ and using polynomials of degree $Y^{o(1)}$.

Indeed $Z_\sigma(u)\le 2u^{\sigma-1}(1-u)^\sigma$, so the maximum is attained in the interior and depends continuously on $\sigma>1$. Each $w$ is at least four, giving strict decrease and convergence to zero. The numerical bounds are proved in Section 6. Existence also follows without computation since $Z_1(u)$ tends to two at zero.

## 2. A lower estimate for the cost of a block

Fix a nonempty prefix, and let $F=P/z$ as a series in $u$. Its coefficients are all at least $H$ because $P$ is a nonnegative sum of monomials $z^j$ with $j\ge2$. This property persists by the [monomial expansion](../round11/sieve.md#1-paths-and-orders-modulo-primes). A letter replaces $F$ by
$$
 \frac{A_{s,d}F-H}{u}.
$$
In a block of $n$ letters, choose an initial exponent $h_0\ge0$ from $F$ and a term of degree $k_i$ from each $A_i$. The contribution to the final count survives exactly when
$$
 h_j=h_0+\sum_{i\le j}(k_i-1)\ge0\quad(1\le j\le n),\qquad h_n=0.
$$
Each choice then contributes at least $H$ times the product of the selected coefficients, with each choice counted once. We can also distinguish separate factors in each $A_i$ by convolution.

**Block lemma.** Suppose all $s_i\le M$ with $M\ge2$. There are $1/2\ge u_1\ge\cdots\ge u_n\ge1/(M+4)$ depending only on the letters such that the count ratio $B=H_{\rm end}/H$ satisfies
$$
 \log B\ge\sum_{i=1}^n\log w_i(u_i)-C n^{2/3}\log(M+4) . \tag{2}
$$
The constant is absolute.

**Choice of the parameters.** Minimize $\sum_i\log w_i(e^{t_i})$ under $0>t_1\ge\cdots\ge t_n$, and put $u_i=e^{t_i}$. Each term diverges at either endpoint, so a minimum exists. At $u_i$, independently draw a degree $k_i$ with probabilities $[u^k]A_i\cdot u_i^k/A_i(u_i)$. Write $\mu_i=\mathbb E k_i$. The derivative of term $i$ is $\mu_i-1$, increasing in $t_i$ since the second derivative is the variance. Each constant block of the minimizer has derivative sum zero by perturbing that whole maximal block in either direction. Increasing any initial segment is feasible for small perturbations. Therefore
$$
 S_j=\sum_{i\le j}(\mu_i-1)\ge0,\quad S_n=0,\qquad
 \sum_i t_i(\mu_i-1)=0. \tag{3}
$$
A $z$ factor gives a geometric degree of mean $u/(1-u)$. A $K$ factor gives zero or $2$ plus a geometric degree, with mean $u^2(2-u)/((1-u)(1-u+u^2))\le 4u^2$ for $u\le1/2$. Thus at $u=1/(M+4)$ the total mean of each letter is at most $(M+1)/(M+3)+4/(M+4)^2<1$. At $1/2$ it is at least one. The zero sums on constant blocks give the asserted range.

**A path ending exactly at zero.** Draw all $s_i+1$ factors $z$ and the optional $K$ independently within each letter. Every elementary degree has mean at most one and variance at most a constant times its mean. For $K$ this follows from the bounded second moment given a positive draw, uniformly on $u\le1/2$. Each has probability of zero at least $\exp(-\mathbb E k)$, since the logarithm of its generating function at $u$ is bounded by its mean (for $K$, use $\log(1+u^2z)\le u^2z$ and the displayed mean).

Put $a=n^{2/3}$. For large $n$ take the shortest suffix of **elementary factors** whose expected sum is at least $3a$. This sum is at most $3a+1$, as the total is $n$. Force every draw there to be zero, an event of probability at least $\exp(-3a-1)$. Independently, the remaining centered partial sums all have absolute value at most $a$ with probability at least $1-O(n/a^2)$, by the maximal inequality for independent centered variables. Indeed at the first crossing the conditional expected square of the final centered sum is at least $a^2$, and the total variance is $O(n)$.

On this event choose $h_0=n-\sum_i k_i\ge 2a$. Before the first letter touched by the forced suffix, (3) gives $h_j\ge h_0-a$. From the end of that letter onward every remaining degree is zero, so $h_j=n-j$. This handles a cut inside a letter as well. The choice of initial exponent is unique for each draw.

**Weight of the event.** For every such draw the product of elementary coefficients equals its probability times
$$
 \prod_i w_i(u_i)\,\exp\left(-\sum_i t_i(k_i-1)\right).
$$
The partial sums of $k_i-\mu_i$ are bounded in absolute value by $4a+1$. By (3) and summation by parts the exponent in the exponential has absolute value at most $2(4a+1)\log(M+4)$. The event probability and the lower bound on coefficients of $F$ now prove (2). For bounded $n$ enlarge the absolute constant, using $B\ge1$ and $u_i=1/(M+4)$ in (2), for which $\log w_i=O(\log(M+4))$.

## 3. Summing over bounded letters

For every fixed $\sigma>1$, (2) yields
$$
 \sum_{|\omega|=n,\ s_i\le M} B(\omega)^{-\sigma}
 \le Q_\sigma^n\exp\left(C_\sigma n^{2/3}\log(M+4)\right). \tag{4}
$$
In fact the same estimate holds with each $B$ replaced by its infimum over all nonempty starting prefixes. Round each $t_i$ down to the next multiple of $n^{-1/3}$. Since $A_i$ is increasing, this raises $\log w_i$ by at most $n^{-1/3}$. The list stays monotone. There are at most $(n+1)^{O(n^{1/3}\log(M+4))}$ possible lists, by recording the multiplicity of each grid point. For a fixed list drop the restriction of producing that list and sum the product of the inverse powers over all letters independently. Each position costs at most $Q_\sigma$. The rounding and list count fit in (4).

## 4. Removing the cutoff

Take $\sigma>\alpha$. We show the total inverse $\sigma$-power weight through ratio $X$ from a nonempty prefix is $\exp(o(\log X))$ uniformly. Write $N=\log X$. Every single ratio is $s+D/H\ge s+2$, so lengths are $O(N)$ and
$$
 \sum_i \log(s_i+2)\le N.
$$
A direct substitution of the largest possible shift into (4) would lose too much. Instead set $T_0=\log N$, $T_{j+1}=T_j^5$, taking all intervals $(T_j,T_{j+1}]$ with $T_{j+1}\le N$. Their number $J$ tends to infinity. For each word choose one such interval $(T,T^5]$ in which the sum of $\log(s_i+2)$ for letters in the interval is at most $N/J$.

* At **medium** positions $T<\log(s_i+2)\le T^5$, replace the shift by two, keeping the mode. All later series coefficients can only decrease by the positive convolution rule in Section 2. The original inverse weight is therefore at most the modified one. Given the positions and modes, there are at most $\exp(2N/J)$ ways to restore the original shifts, by weighting each assignment by $\prod(s_i+2)^{-2}$ and using $\sum_{s\ge0}(s+2)^{-2}<1$.
* At **large** positions $\log(s_i+2)>T^5$, charge the individual factor $(s_i+2)^{-\sigma}$. Summing over letters costs at most a fixed constant per position. There are $h\le N/T^5$ such positions.
* The remaining $h+1$ runs, including the modified medium letters, have shifts at most $e^T$. Apply (4) using the infimum version separately on each run. Since $Q_\sigma<1$, the total logarithmic cost for run lengths $n_j$ is at most
$$
 C_\sigma T\sum_j n_j^{2/3}
 \ll_\sigma T N^{2/3}(h+1)^{1/3}
 \ll_\sigma N/T^{2/3}=o(N).
$$

There are $\exp(o(N))$ choices of length, interval and positions, since at most $N/\log N$ positions are marked among $O(N)$ and each has two possible marks. All bounds are uniform, proving the stated weight estimate. Consequently the count is at most $X^{\sigma+o(1)}$. Taking a slightly smaller exponent above $\alpha$ absorbs the error. The empty prefix follows by summing over the at most two initial modes for each initial count $s\ge2$, since $\sum s^{-\sigma}<\infty$. This proves the uniform upper bound. Dyadic summation with slack also gives a finite total inverse $\sigma$-power weight over all continuations for every $\sigma>\alpha$.

## 5. Coprime lower bound

Fix $1<\sigma<\alpha$. Choose $u$ and a finite cutoff $M\ge2$ with $\sum_{s\le M}w_{s,d}(u)^{-\sigma}>1$, summing both allowed modes. Use these summands normalized to total one as independent letter probabilities. Start at $P_0=z^2+z^3$. At the fixed $z=(1-u)^{-1}$ each evaluation grows by at most the factor $w_{s,d}(u)$.

The [prime-order argument and restoration lemma](../round11/sieve.md#1-paths-and-orders-modulo-primes) apply to any such fixed cutoff. For clarity, in Sections 1–3 there replace the degree increment $98$ by $M+2$, the common denominator by $z^{(M+2)J}(z^2-z+1)^J$, the degree bound $100J$ by $(M+4)J$ and the window divisor $200$ by $2(M+4)$. The reversed summands have denominator exponents at most $(M+2)J$ at zero and at most $J$ on the quadratic, as required. The probability estimates use only two positive atoms of $s+d$ and constants depending on the fixed law. The forty successive windows still have size at least $n^{1/5}$ for sufficiently large $n$. Section 4 requires only the degree and logarithmic count bounds $O_M(n)$, which hold here.

Specifically take $n=\lceil2\log Y\rceil$, $V=Y\exp(-\sqrt n)$, and stop when the product of weights first exceeds $V/(w_{\max}P_0(z))$. This occurs by $n$ since each weight is at least four. The count is then at most $V$, and each stopped prefix has probability $O(V^{-\sigma})$. With probability $1-o(1)$ all prime orders through this time are at most $\lceil n^{1/4}\rceil$. The elementary restoration appends that many ordinary letters with count cost $\exp(O(n^{1/4}\log^2 n))\le \exp(\sqrt n)$ and final degree $\exp(O(\log^2 n))$. Distinct stopped prefixes are incomparable, so their completions are distinct. Hence $U(Y)\ge Y^{\sigma-o(1)}$. Taking fixed exponents arbitrarily close to $\alpha$ proves (1). If a single family is desired, increase the cutoff along a sequence of sufficiently late thresholds so the degree stays $Y^{o(1)}$.

## 6. Numerical certificate and scope

[The certificate](pressure.py) checks $Z_{147/128}(1/16)>1.00001$. For $\sigma=263/229$ use $Z_\sigma\le 2u^{\sigma-1}$ through $1/256$. On each of the [remaining intervals](pressure.txt), upper bound $u^\sigma$ at the right endpoint and both $q$ and $K^{-\sigma}$ at the left endpoint in the positive formula of Section 1. For a rational $x=A/B$ and exponent $p/q$, the endpoints $m/10^{10}$ and $(m+1)/10^{10}$ are verified by comparing $m^q B^p$ and $(m+1)^q B^p$ to $10^{10q}A^p$. Floating point only suggests $m$.

The conclusion $U(Y)/R(Y)=Y^{-o(1)}$ allows the proportion to tend to zero. It gives no positive lower density. In the [projection argument](../round11/projection.md), the sufficient threshold on the exponent of matching triple pairs becomes $2\alpha-1$, strictly above $83/64$. The threshold still requires a bound for long collisions, and (1) by itself says nothing about the number of distinct residues or the prime-row constant.
