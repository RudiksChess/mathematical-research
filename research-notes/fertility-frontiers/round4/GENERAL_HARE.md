# A multiplicity-dependent bound for short hare witnesses

**Proposed theorem.** Fix $k\ge2$. Every positive integer $f$ occurs as the hare fertility of a $k$-uniform word of length $O_k(f^{1/(2k)})$. In particular, a prescribed arbitrarily small positive exponent can be achieved by fixing the multiplicity large enough. The constants depend on that fixed multiplicity. This does not give a subpolynomial bound at a single fixed multiplicity.

This is a written proof for independent review. It generalizes the quadratic correction of [the square-root argument](../SHORT_HARE.md) and uses the finite-field interval-product estimate in [the fourth-root argument](../round2/FOURTH.md). It uses the [uniform-word manuscript](https://github.com/RudiksChess/stack-sorting-fertility) for the hare inverse recurrence and uniform completion. No priority or formal verification claim is made.

## 1. Corrections of all orders through k

Use $G_W(t)=\sum_{j\ge0}C_j(W)t^j$ for the hare cut series and $z=(1-t)^{-1}$. Each $C_j$ sums products of fertilities over all ordered splits into $j+1$ possibly empty pieces.

Appending a fresh maximum acts by $L(G)=z(G-G(0))/t$. For two nonempty words on strictly separated alphabets, higher first, concatenation multiplies their series with an extra factor $t/z$. Thus concatenation followed by appending a fresh maximum multiplies their series exactly. A multiplier $z^b$ costs $b$ new symbols for $b=0$ or $b\ge2$, by wrapping the word in $x^a W y$ for $a\in\{1,2\}$ and fresh $y>x$ above $W$.

For $1\le r\le k$ prepend $r$ fresh strictly decreasing symbols above $W$, giving $Y$ with series $t^r z^r G_W$. Choose a fresh maximum $m$ above $Y$. For each $1\le i\le r$,
$$
G_{Y m^i}=t^{r-i} z^{r+1} R_i G_W,\qquad
R_i=1+z\sum_{a=1}^{i-1}t^{a+1}R_{i-a}.
$$
Indeed, if all $i$ maxima lie in the last nonempty piece, the contribution is $zG_Y/t^i$ by the root rule and vanishing of the first $i$ coefficients of $G_Y$. Otherwise that piece consists of $a<i$ maxima alone and contributes $tzG_{Ym^{i-a}}$. Substitution proves the formula. Subtracting consecutive recurrences and inducting gives $R_1=1$ and
$$
R_j-R_{j-1}=t^j+O(t^{j+1}),\qquad
S_j=R_j/R_{j-1}=1+t^j+O(t^{j+1}),\quad 2\le j\le k.
$$
In the difference the new summand is $zt^jR_1$, and the other differences have order at least $j+1$.

For $m\le k$ we may therefore multiply any nonempty word's series by
$$
P=z^B\prod_{j=2}^m S_j^{h_j}
$$
using integer parameters $h_2\ge\cdots\ge h_m\ge0$ and $B\ge 2+3h_2+h_3+\cdots+h_m$ for $m\ge2$. Use the $r$-symbol construction $h_r-h_{r+1}$ times for $2\le r\le m$, with $h_{m+1}=0$, and supply the remaining $z$ powers by wraps. For $m=1$ simply use $B\ge2$. The length added is $O_m(B)$. Every auxiliary letter occurs at most $m$ times for $m\ge2$, or at most twice for $m=1$.

## 2. A box of integer coefficient vectors

Apply $m$ stages, each a multiplier of the preceding kind followed by one lift $L$. On an input series $G$, the final constant coefficient is $[t^m] A G$ for a polynomial $A=1+\sum_{j=1}^m A_j t^j$. Call $A$ attainable with budget $s$ if at most $s$ symbols in total are added. At stage one we may use corrections through order $m$, then through order $m-1$ at the second stage, and so on.

**Box lemma.** For fixed $1\le m\le k$ there are positive constants $a_1,\dots,a_m,\eta,C$ such that for all sufficiently large real $N$ every integer vector satisfying
$$
|A_j-a_jN^j|\le\eta N^j\quad(1\le j\le m)
$$
is attainable with budget $CN$.

For $m=1$ choose $a_1=1,\eta=1/4$ and $B=A_1$. For the inductive step take the constants $a'_1,\ldots,a'_{m-1},\eta'$ of the preceding box, with $a'_0=1$. The following identity allows one to construct the first stage before recursing. The suffix acts by $[t^{m-1}] A' G$ with $\deg A'\le m-1$. Prepending a multiplier $P$ and a lift yields
$$
[t^m] A'zPG - G(0)[t^m]A'z .
$$
Consequently it suffices to solve
$$
[t^m]\frac{A}{P}=0,\qquad A'=\left[(1-t)\frac{A}{P}\right]_{<m}.
$$
Here $[\cdot]_{<m}$ denotes truncation. Indeed $A'z$ then agrees with $A/P$ through degree $m-1$ and $[t^m](A'zP-A)=[t^m]A'z$, giving the identity above.

We give the rounding argument in detail. Work to degree $m$ in $u=Nt$. Pick a large constant $K$ depending only on the preceding box and $m$. Define the new center by the coefficients of
$$
\exp(Ku)\left(1+\sum_{j=1}^{m-1}a'_j u^j\right)\pmod {u^{m+1}}.
$$
Put $H=A(u/N)$. For real parameters $B=xN$ and $0\le h_j\le K N$, the coefficients through degree $m$ of
$$
H(1-u/N)^B\prod_{j=2}^m S_j(u/N)^{-h_j}
$$
converge uniformly to those of $H\exp(-xu)$ as $N\to\infty$, for $H$ in a bounded neighborhood of the center and $x\in[K-1,K+1]$. This follows by finite binomial expansion, since each $S_j-1$ starts at degree at least two. Real powers here use the formal binomial expansion only.

Choose $\rho>0$ so that the intervals $[a'_i-3\rho,a'_i+3\rho]$ lie inside the old box in normalized coordinates and have positive lower endpoints for $i<m$, including positivity at $i=0$. Put $c=\min_{i<m}(a'_i-3\rho)>0$ and $D=\max_{i<m}(a'_i+3\rho)$. Choose $K$ so large that
$$
\Delta=K/(10m^2)>10(D+1)/c+10 .
$$
For this fixed $K$, shrink the new box width $\eta$ and choose $0<\gamma<1/2$ so that at all $|x-K|\le2\gamma$ the limiting coefficients through $m-1$ differ from $a'_i$ by less than $\rho$. Moreover, the limiting degree-$m$ coefficient has opposite strict signs at $K-\gamma$ and $K+\gamma$ throughout the box. This is possible by continuity since at the center it vanishes at $K$ with derivative $-a'_{m-1}<0$. For sufficiently large $N$ these signs persist with any admissible $h_j$ in the indicated bounded ranges, and the lower coefficients differ by at most $2\rho$. In particular $[t^i]A/P$ lies between $cN^i$ and $DN^i$ for $i<m$ throughout this neighborhood.

Initially set $h_j=\lfloor(m-j+1)\Delta N\rfloor$. With these fixed values, find a real root $B$ in $[(K-\gamma)N,(K+\gamma)N]$ by the intermediate value theorem. Round $B$ to the nearest integer. In the original variable $t$ the residual $[t^m]A/P$ has magnitude at most $DN^{m-1}$ for large $N$, since differentiating in $B$ multiplies $A/P$ by $\log(1-t)=-t+O(t^2)$. The bounded lower coefficients make the derivative at most $2D N^{m-1}$ in magnitude.

For $j=2,\ldots,m$ in order, adjust only $h_j$ within $\Delta N/3$ of its initial value. At the start of this adjustment the residual has magnitude at most $DN^{m-j+1}$. Its derivative in $h_j$ is
$$
-[t^m]\left((A/P)\log S_j\right)
= -[t^{m-j}]A/P+O_m(N^{m-j-1}).
$$
The error is zero for $j=m$. Thus the derivative is negative with magnitude between $cN^{m-j}/2$ and $2DN^{m-j}$. Our choice of $\Delta$ allows a real root strictly inside the permitted interval, with room to round to the nearest integer, leaving residual at most $DN^{m-j}$. The sizes and order of all $h_j$ remain admissible since adjacent centers differ by $\Delta N+O(1)$ and $3h_2+h_3+\cdots+h_m < K N/2$. At $j=m$ the slope is exactly $-1$ and the residual before adjustment is integral, since all series have integral coefficients at integer parameters. Hence this last step cancels it exactly.

The desired $A'$ is integral and in the old box, since multiplication by $1-t$ changes normalized coefficients by $O_m(1/N)$. The induction adds only $O_m(N)$ new symbols. This proves the box lemma.

## 3. Encoding f

Take $m=k$. Let $q$ be a sufficiently large prime. We can choose $m$ digits $s_i\in[0,(q-2)/3]$ with
$$
\prod_i s_i\equiv f\pmod q,\qquad e_j(s_1,\ldots,s_m)\not\equiv0\pmod q\quad(1\le j<m),
$$
where $e_j$ is the elementary symmetric polynomial. If $q\mid f$ choose zero and $m-1$ ones. Otherwise take $m-2$ ones and digits $a,b$ with $ab\equiv f$ from the interval-product lemma of FOURTH.md. For each $j$, the expression $e_j$ is affine in $a+b$ with nonzero slope $\binom{m-2}{j-1}$ modulo $q$. Thus at most two candidate pairs are lost per $j$, and the lemma gives asymptotically $q/9$ candidates.

For each digit use the $O(q)$-letter word of series $L(z^q R_2^{s_i})$ from the fourth-root argument. Join their $m$ series by exact multiplication and call the result $G=\sum_i g_i t^i$. For $0\le i\le m$,
$$
g_i=O_m(q^{m+i}),\qquad g_0=q^m,\qquad
g_i/q^{m-i}\equiv e_i(s_1,\ldots,s_m)\pmod q.
$$
For the bound, a single factor has coefficient $O_m(q^{j+1})$ in degree $j$ by finite expansion. For the congruence, its constant term is $q$, its linear coefficient is $q(q+3)/2+s_i$, and in any product term of degree $i$ involving fewer than $i$ nonconstant factors there is an additional factor $q$.

Choose a large fixed $J$ and use Bertrand's postulate to take
$$
f^{1/(2m)}/(2J)\le q\le f^{1/(2m)}/J,\qquad N=(f/(a_m q^m))^{1/m}.
$$
Then $q,N=\Theta_m(f^{1/(2m)})$, and $q/N\le a_m^{1/m}/J^2$ can be made arbitrarily small. We need $\sum_{j=0}^m A_j g_{m-j}=f$ with $A_0=1$. Since $g_m\equiv f\pmod q$, choose $A_j$ successively for $1\le j<m$, nearest to $a_jN^j$ in the unique residue class modulo $q$ making the partial sum correct modulo $q^{j+1}$. This is possible by the nonzero digits above. Each displacement is at most $q/2$, so the first $m-1$ coefficients belong to the box for $J$ large. Finally set
$$
A_m=\left(f-\sum_{j=0}^{m-1}A_j g_{m-j}\right)/q^m.
$$
It is integral, and its difference from $a_m N^m$ is $O_m(\sum_{j<m}N^j q^{m-j})=O_m((q/N)N^m)$, so it also belongs to the box for large enough $J$. The box lemma realizes the count in $O_m(N+q)$ symbols. All multiplicities are at most $k$, and the original completion lemma gives a $k$-uniform word with the claimed bound.

## 4. Reproduction and scope

Run `python3 general_hare.py` with Python 3.9 or newer. The tests compare the corrections through degree ten on 36 actual words, count 21 complete seeds by the binary first-maximum recurrence, check all residues modulo 503 for degrees two through eight, and reconstruct 15 large arithmetic targets by integer bisection. The latter tests use targets near selected integer centers and evaluate the resulting parameters symbolically. They do not materialize the large words or constitute an all-input implementation of the asymptotic argument.

A separate [quantitative argument](VARIABLE_HARE.md) tracks the dependence of the constants on $k$.
