# A projection with ordinary shifts divisible by prime powers

**Rudik Rompich · Round seventeen · proof draft for independent review**

This is an arithmetic version of [the moment-curve argument](roots.md). Congruences replace the real boxes, so that the Vandermonde test has no loss depending on its conditioning. The permitted initial order is now $o(L/\log L)$. Common shifts can simultaneously reduce the prime orders of nonunit inputs.

Throughout use logarithms to base two and Shannon entropy in bits. All little-oh estimates refer to $L\to\infty$. They are uniform over the orders used in one descent.

## 1. Statement

Suppose $k_0\to\infty$, $k_0=o(L/\log L)$, and we have one polynomial $P(z)$ per **exact** record through order $k_0$ at $z=1$. Assume the following.

* The family is nonempty with log cardinality at most $L$. The polynomials are monic with nonnegative integer coefficients, positive variance, $\log P(1)\le L/4$ and $\log\deg P=O(\log L)$.
* The order at $z=1$ modulo every prime is at most $k_0/2$ for every polynomial.

For any fixed integer $K\ge10^6$, ordinary lifts with one common shift per order, keeping a subset of the outputs at each step, produce distinct **normalized unit records of order $K$** with
$$
 \begin{aligned}
 \text{loss in log cardinality}&\le 600 L/\sqrt K+o(L),\\
 \text{increase in maximum log count}&\le400 L/\sqrt K+o(L),\\
 \text{maximum log degree}&\le200 L/K^{3/2}+o(L).
 \end{aligned} \tag{1}
$$
All shifts are at least two. The same estimates hold with all budgets and logarithms simultaneously converted to natural units. No assumption about the number of histories representing a record is used. When starting with words in a family closed under ordinary lifts, only that closure is needed for realizability.

## 2. One-step parameters

At current order $k_0\ge k>K$ use the exact record
$$
 X=(X_i)_{i=0}^k,\qquad X_i=((z\,d/dz)^i P)(1),\qquad H=X_0,\quad D=X_1.
$$
The lift $Q=z^2(z^s P-H)/(z-1)$ identifies exactly the records on each line parallel to
$$
 v(s)=(1,-s,(-s)^2,\ldots,(-s)^k)
$$
by [the lift identity](roots.md#5-applying-the-estimate-to-ordinary-lifts). Write $Y_s(X)$ for the image, i.e. the exact new record through order $k-1$.

For now assume $\log H\le L$, $\log\deg P\le L$. Permit each input to exclude one residue of $s$ at every prime on its own list of $O(L)$ primes. Select one prime $p\in(L^{20},L^{21}]$ absent from the lists of at least half the current inputs. Indeed the number of primes here exceeds any constant times $L$ for large $L$, and averaging over these primes proves the assertion. Even the elementary lower bound $\pi(x)\gg x/\log x$ suffices. Indeed $\binom{2m}{m}\ge4^m/(2m+1)$ and each prime power contribution to this binomial coefficient is at most $2m$ by the factorial valuation formula. Discard the other inputs at cost at most one bit.

Set
$$
 d=\log p,\quad T=L/d,\quad
 B=8\left\lceil 12T/k^{3/2}+(T/k)^{2/3}\right\rceil,\quad h=B/8,
 \qquad W_k=L/k^{3/2}+(L/k)^{2/3}(\log L)^{1/3}.
$$
We have $T/k\to\infty$ uniformly and $Bd\le96 W_k$ for large $L$. Indeed $Bd\le96 L/k^{3/2}+8d^{1/3}(L/k)^{2/3}+8d$ and $d\le21\log L$. Take an integer $0\le w<B$ and shifts
$$
 s=p^w t,\qquad 2\le t<p^B,\qquad p\nmid t. \tag{2}
$$
In particular $\log s\le192 W_k$. Each input allows at least $p^B/L^3$ choices of $t$. To prove this, sieve the interval in $t$ by one class at each listed prime through $L^4$ (the multiplier $p^w$ is invertible there). Use [the elementary sieve bound](rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) with $Z=L^4$, giving $\gg p^B/\log L$ survivors since $B\to\infty$. Removing the multiples of $p$ and the classes at the remaining primes costs at most $p^{B-1}+O(L(p^B/L^4+1))$, negligible.

At fixed $w$ take $X$ uniform on the remaining family, then $S=p^w t$ with $t$ conditionally uniform on the allowed choices for $X$. Thus $H(X\mid S)\ge H(X)-3\log L$ in entropy notation. We will prove
$$
 \frac1B\sum_{w=0}^{B-1} H(X\mid S,Y_S(X))\le 260 W_k. \tag{3}
$$
As in [the real-scale estimate](roots.md#1-the-projection-estimate), the conditional image entropy is bounded by the logarithm of the largest available image. Hence we can select one $w,s$ losing at most $270 W_k$ bits in exact log cardinality, including the initial bit and $3\log L$. All estimates concern the original law of $X$ after choosing $p$, common to the different $w$.

## 3. An arithmetic graph inside a box

Use the three groups of consecutive integer indices
$$
 J_1=[0,k/6],\qquad J_2=[5k/12,7k/12],\qquad J_3=[5k/6,k]
$$
with only integer points taken. The gap between any two groups is at least $k/4$. For $b\ge0$ define
$$
 G_J(x;w,b)=(x_i\bmod p^{b+iw})_{i\in J}.
$$
An exponent zero gives the trivial residue. Use integer $b$, with levels spaced by $h$. The coarse box at $b$ is partitioned into finer boxes at $b+B$.

Let $c=1/16$, $\rho=L^{-8}$. In one coarse box for one group $J$, take any set of at most $p^{ckB}$ finer boxes. Connect two by color $t$ in (2) when two representatives $x,y$ have
$$
 Y_s(x)=Y_s(y),\qquad
 x_0\equiv y_0\pmod{p^b},\qquad x_0\not\equiv y_0\pmod{p^{b+h}} . \tag{4}
$$
For the graph use all colors in (2) without the input sieve. The finer boxes are necessarily distinct. Indeed, subtract the common coarse residue in each coordinate and divide by $p^{b+iw}$ to represent a finer box by a vector modulo $p^B$. Each edge when traversed has displacement
$$
 (\alpha(-t)^i)_{i\in J}\pmod{p^B},
 \qquad \alpha=(y_0-x_0)/p^b,\quad \nu_p(\alpha)<h. \tag{5}
$$
This uses $p\nmid t$.

**Claim.** One may orient the edges so that each vertex has outgoing edges of at most $\rho p^B$ different colors.

Otherwise, by successively deleting vertices with at most this many incident colors and orienting their edges to later vertices, we obtain a nonempty subset of minimum color count greater than $\rho p^B$. Fix a start in it. Walk $m=\lfloor |J|/2\rfloor\ge k/13$ steps, keeping all colors distinct modulo $p$. At most $m p^{B-1}<\rho p^B/2$ colors are forbidden by this condition at any step. Select one possible neighbor when a color is chosen. This gives at least $(\rho p^B/2)^m$ ordered color lists.

If two walks reach the same box, their displacement sums agree modulo $p^B$. For each color $t_j$ in the first walk, multiply coordinate $i$ by $(-1)^i$ and test the resulting equations with the polynomial
$$
 U^{\min J}\prod_{a\ne j}(U-t_a)\prod_{a=1}^m(U-t'_a)
$$
where primes distinguish the second walk. All degrees lie in $J$. By (5),
$$
 \alpha_j t_j^{\min J}\prod_{a\ne j}(t_j-t_a)\prod_a(t_j-t'_a)\equiv0\pmod{p^B}.
$$
The first power and first product are units, and at most one factor in the last product is a nonunit. Hence $t_j$ agrees with some $t'_a$ modulo $p^{B-h}$. For each endpoint fix a reference list. There are at most $(m p^h)^m$ lists there. Consequently there must be at least
$$
 (\rho p^{B-h}/(2m))^m\ge p^{m(7B/8-1)}>p^{ckB}
$$
endpoints, a contradiction. Here $\rho/(2m)\ge p^{-1}$ for large $L$, and $B>16$ eventually, so $(7B/8-1)/13>B/16$. This proves the claim.

## 4. A small entropy loss per level unless two groups are large

In units of base $p$ define
$$
 R_J(x;w,b)=-\log_p\Pr\{G_J(X;w,b)=G_J(x;w,b)\}.
$$
In particular $0\le R_J\le T$. Call a group heavy at $x,w,b$ when
$$
 R_J(x;w,b+B)-R_J(x;w,b)\ge ckB .
$$
Let $A(w,b)$ be the event that at least two of the three groups are heavy. For a light group the finer box has conditional mass greater than $p^{-ckB}$ within its coarse box, so there are at most $p^{ckB}$ such finer boxes in that coarse box. Orient their graph by Section 3, before drawing the shift, for every group and coarse box.

Write $Z_b=X_0\bmod p^b$. Given $S,Y_S(X),Z_b$, take an independent sample $X'$ from the conditional law of $X$. Write $Z'_{b+h}=X'_0\bmod p^{b+h}$. If $Z_{b+h}\ne Z'_{b+h}$, the two samples satisfy (4), so their coarse boxes agree in every group. If neither endpoint belongs to $A(w,b)$, the two endpoints have some common light group among the three. In that group their finer boxes have an edge of the realized color, outgoing at one endpoint. By conditional exchangeability and the union bound,
$$
 e_b:=\Pr(Z_{b+h}\ne Z'_{b+h})
 \le 2\Pr(A(w,b))+6 L^3\rho .
$$
Indeed the unconditional probability of a specified group's outgoing color at the first endpoint is at most $L^3\rho$ by conditioning on $X$ alone, since the shift distribution then gives each possible color probability at most $L^3/p^B$. This is why the orientations must be independent of the sampled shift.

Conditional independence lets us include $X'$ on the conditioning side of the entropy below at no cost. Record first the discrepancy indicator and then, only in case of a discrepancy, one of $p^h$ possible finer residues. With $H_2$ denoting binary entropy this gives
$$
 H(Z_{b+h}\mid S,Y_S(X),Z_b)
 \le H_2(e_b)+e_b hd
 \le 2e_b hd+3p^{-h}. \tag{6}
$$
The last inequality follows by bounding binary entropy by cross entropy with the trial probability $p^{-h}$ and using $-\log(1-p^{-h})\le3p^{-h}$. In particular we do not lose a fixed bit per level.

## 5. Counting simultaneous crossings

For fixed $x,J$, $R_J$ is nondecreasing in $b$. If $w'>w$ then
$$
 R_J(x;w,b+\min J\,(w'-w))\le R_J(x;w',b)
 \le R_J(x;w,b+\max J\,(w'-w)). \tag{7}
$$
A threshold $u\in[0,T]$ is crossed when $R_J(x;w,b)<u\le R_J(x;w,b+B)$. If it is crossed at $w,b$ and $w',b'$ with $w'>w$, (7) forces
$$
 b-B-\max J\,(w'-w)<b'< b+B-\min J\,(w'-w).
$$
At fixed $w$ at most eight multiples of $h=B/8$ cross it. Indeed if $b'\ge b+B$, crossing at $b$ implies $R_J(x;w,b')\ge u$, excluding a crossing at $b'$. Thus simultaneous crossings in two distinct groups of two fixed thresholds occur for at most $1+8B/k$ different integer $w$, and at most eight $b$ per such $w$, by the gap $k/4$. If two groups are heavy the measure of their crossed threshold pairs is at least $(ckB)^2$. Integrate over $[0,T]^2$ and sum over the three choices of pairs of groups to get, pointwise in $x$,
$$
 \sum_{w,b}\mathbf1_{A(w,b)}(x)
 \le 24(1+8B/k)\,T^2/(ckB)^2. \tag{8}
$$

Sum (6) over $b=0,h,2h,\ldots$ until $p^{b+h}>2^L$. As the last residue determines $X_0$ and the line image and $X_0$ determine $X$, the sum on the left is the entropy in (3) at that $w$. The errors from $L^3\rho=L^{-5}$ and $p^{-h}$ over at most $1+T/h$ terms are $o(1)$ uniformly. By (8) the remaining terms averaged over $w$ total at most the following, using $4hd\cdot24/B=12d$
$$
 12 c^{-2}d\left(\frac{T^2}{k^2 B^2}+\frac{8T^2}{k^3 B}\right).
$$
The two expressions inside the parentheses are at most $(T/k)^{2/3}/64$ and $T/(12 k^{3/2})$, respectively. Thus the bound is at most $48d^{1/3}(L/k)^{2/3}+256 L/k^{3/2}$. Using $d\le21\log L$ and absorbing the uniform $o(1)$ proves (3).

## 6. The descent with nonunit inputs

At each step use as the list the primes dividing $N=H X_2-D^2$ but not $H$, and exclude $s\equiv-D/H$ there. The positive variance gives $N>0$, and $N\le H^2(\deg P)^2$ gives $O(L)$ primes under the provisional size bounds. As in [the restoration identity](../round11/sieve.md#4-restoration-lemma), $H_+=sH+D$ and $2HD_+=H_+^2+3HH_++N$. If $p'\nmid H$ these conditions prevent $p'$ from dividing both $H_+$ and $D_+$. If $p'\mid H$, the order modulo $p'$ of the polynomial at one drops by exactly one, since $z^s$ and $z^2$ are units there and division by $z-1$ removes one zero. Thus after $k_0-K$ lifts all surviving records are units, even if their original orders were as large as $k_0/2$. The lifts preserve monicity, nonnegative coefficients and positive variance. The argument applies to each retained representative separately.

For completeness
$$
 \sum_{k=K+1}^{k_0} W_k
 \le 2 L/\sqrt K + 3 (L^2 k_0\log L)^{1/3}
 =2 L/\sqrt K + o(L).
$$
The log cardinality loss in selecting the exact records is at most $270$ times this bound. Up to and including the step at order $k$, the polynomial degree is at most the initial degree plus $k_0(2^{192W_k}+1)$, since $W_k$ grows during the descent. Its logarithm is at most $192 W_k+O(\log L)$. The same bound holds for the log count ratio $s+D/H$. Thus the log count increases by at most $384 L/\sqrt K+o(L)$ since $k_0\log L=o(L)$. These estimates imply both provisional bounds $\log H,\log\deg P\le L$ inductively. At the end the log degree is at most $192 L/K^{3/2}+o(L)$. Within one normalized class, the possible exact means $D/H$ differ by integers and all lie between zero and the degree. A fixed mean in that class determines the exact record. Thus normalization costs at most $192 L/K^{3/2}+o(L)$ further bits. This proves (1).

## 7. Finite checks

Run [rootadic.py](rootadic.py) with Python 3 in this directory to reproduce [the output](rootadic.txt). It uses the polynomial routines of [roots.py](roots.py) and checks the arithmetic of the scaled edge coordinates, pairs of walks with exact endpoint coincidences modulo prime powers, simultaneous threshold crossings and restoration from repeated factors with nonunit counts. The example reaches eight levels for one threshold pair at fixed $w$. The tests concern finite identities, independently of the asymptotic sieve and entropy arguments.
