# Rigidity in the last two operations after any prefix

Fix any restricted history $P$, however long. The normalized triple
$$
 (H,D\bmod H,N),\qquad N=2HE-D(D+H)
$$
**determines the continuation among all legal continuations of length at most two**. The continuation may have either mode at either step. No unit condition is imposed.

For the empty prefix this follows from [the stronger depth-two theorem](rigidity.md). Here we prove the assertion after a nonempty prefix. In fact any counterexample must have at least two steps on both sides after the longest common prefix and at least three on one side. For a nonempty common prefix, if one side has exactly two steps then the longer side must start with a strictly smaller shift. This does not determine the prefix from the triple.

## 1. Moments

Use $z=(1-u)^{-1}$ and write $P$ also for the prefix polynomial in $z$. A step with parameters $(s,d)$ sends $P$ to
$$
 \mathcal L(z^s K^d P),\qquad
 \mathcal L(f)=z^2(f(z)-f(1))/(z-1),\qquad K=z-1+z^{-1}.
$$
For $d=0$ the shift is zero or at least two, and for $d=1$ it is positive. Sample an exponent $J$ of $P$ with probabilities given by its coefficients divided by $r=P(1)$. Set
$$
 \mu=\mathbb E J,\quad k=\tfrac12\operatorname{Var}J,\quad
 T=\mathbb E(J-\mu)^3/6,\quad W=\mathbb E(J-\mu)^4/24 .
$$
Here $D/r=\mu$ and $N/r^2=2k$. Write $x=\mu+s$. The next count and mean by the [one-step formula](../round11/collisions.md) are
$$
 rx,\qquad m=x/2+3/2+(k+d)/x. \tag{1}
$$
The initial mean is at least $5/2$ from the initial exponent list, and (1) preserves that bound. Hence counts strictly increase. Two single steps with the same count have the same shift and a change of mode changes $D$ by $r$, strictly between zero and $rx$.

We record two moment bounds valid for every nonempty prefix. Put $\ell=\mu-1$, $Y=J-1$, and let $c_j=[u^j]P/(rz)$, meaning the coefficient of the whole quotient. By [log-concavity](../round11/collisions.md#3-a-log-concavity-bound-for-arbitrary-paths),
$$
 c_1=\ell,\quad \ell(\ell+1)/2\le c_2\le\ell^2,\quad c_3\le c_2^2/\ell .
$$
The lower bound is the nonnegativity of variance, since $\mathbb E Y^2=2c_2-\ell$. Thus
$$
 2k\le\ell(\ell-1),\qquad
 -\mu k/3\le T\le\ell(\ell-1)(2\ell-1)/6. \tag{2}
$$
Indeed $\mathbb E[J(J-\mu)^2]\ge0$ gives the lower bound. Using $\mathbb E Y^3=6c_3-6c_2+\ell$ gives
$$
 6T\le6c_2^2/\ell-6(1+\ell)c_2+\ell+3\ell^2+2\ell^3 .
$$
This convex quadratic has endpoint values $\ell(\ell^2-1)/2$ and $\ell(\ell-1)(2\ell-1)$, the second larger for $\ell\ge1$.

## 2. One step versus two

Let the two operations be $(s,d),(t,i)$. Put $p=m+t$ and $A=xp$. Their final count is $rA$. The [quartic formula](rigidity.md#4-recovering-the-parent-count-at-arbitrary-depth) gives variance at least $(A^2-1)/12$ for a single operation reaching that count.

For the two operations the last mean is at most $p+1$. Indeed for $P_1$ the intermediate polynomial, the input $z^t K^i P_1$ has log-concave coefficients in $u$ by the same convolution argument used for (2). Its first three coefficients are $rx,rxp,E_0$, so $E_0\le rxp^2$ and the last mean is $1+E_0/(rxp)$. Thus by (2) the output variance is at most $p(p-1)$. This is below $(x^2p^2-1)/12$ for $x\ge7/2$.

For $5/2\le x<7/2$ we necessarily have $s=d=0$. Equations (1) and (2) give
$$
 11/4\le m\le x+1/x<4 .
$$
Write $k_1,T_1$ for the moments at the intermediate polynomial. The last variance is
$$
 (p^2-1)/12+k_1+i+2T_1/p-(k_1+i)^2/p^2 .
$$
By (2) and $p\ge m$,
$$
 \frac1{12}+\frac{k_1+i}{p^2}+\frac{2T_1}{p^3}
 \le\frac1{12}+\frac3{16}+\frac{16}{225}+\frac5{32}<\frac{25}{48}\le \frac{x^2}{12}.
$$
Here the bounds on $k_1/p^2$ and $2T_1/p^3$ follow by maximizing the increasing products $(1-1/m)(1-2/m)/2$ and $(1-1/m)(1-2/m)(2-3/m)/3$ at four. If $i=1$ then $p\ge m+1\ge15/4$. This proves separation by $N$.

## 3. Comparing two continuations of length two

Put $g=t+3/2$ and $h=x+g$. Then $A=xg+x^2/2+k+d$. Define
$$
 F=(h^3-g^3)/6+(k+d)h+(i-1/24)x,
$$
$$
 M=(h^4-g^4)/24+(k+d)h^2/2+Th+dk+d/12+(i-1/24)A .
$$
For the final polynomial $Q$, the mean and variance are
$$
 3/2+(F+T)/A,\qquad 2(M+W)/A-((F+T)/A)^2-1/12. \tag{3}
$$
To derive them, take $z=e^v$, $V=v/(2\sinh(v/2))=1-v^2/24+O(v^4)$, and $G=e^{-\mu v}P(e^v)/r=1+kv^2+Tv^3+Wv^4+O(v^5)$. Applying the two operations gives
$$
 \frac{e^{-3v/2}Q(e^v)}{rV}
 =\frac{V K^i e^{gv}(e^{xv}K^d G-1)-xv}{v^2}
 = A+(F+T)v+(M+W)v^2+O(v^3),
$$
using $K=1+v^2+v^4/12+O(v^6)$. Taking the first two derivatives of the logarithm gives (3).

Order the first shifts so the other is $s+q$ with $q\ge0$, and denote its modes by $e,j$ and its final shift by $t'$. Write $g'=t'+3/2$. Assume equal final counts. If $q=0$ then $x(g-g')=e-d$ forces $g=g'$ and $e=d$. The last mode is distinguished as in Section 1.

Otherwise $q\ge1$. Set $L=g-g'-q$. Equality of counts gives
$$
 Lx=qg'+q^2/2+e-d>0,\qquad
 g=(Lx+d-e)/q+L+q/2 .
$$
Hence $L$ is a positive integer. Use primes for the expressions evaluated at $(x+q,g',e,j)$. For equal triples (3) requires both
$$
 \Delta:=F-F'\in A\mathbb Z,\qquad
 R:=2A(M-M')-\Delta(F+F'+2T)=0 . \tag{4}
$$

### When $L\ge2$

The slope in $T$ is $2(AL-\Delta)$. With $b=d-e$, multiplying this slope by $12q$ gives
$$
 12L^2 x(x+q)-12b^2-12bq(q+2x)-24iqx+24jq(x+q)+q^4-q^2.
$$
It is at least $12L^2 x^2-12+q^4-13q^2>0$, since $q^4-13q^2\ge-169/4$.

We can use a sharper lower bound on $T$ than (2). Apply Cauchy to $Z=J+s\ge0$ in the form $x\mathbb E Z^3\ge(\mathbb E Z^2)^2$. Since $\mathbb E Z^2=x^2+2k$ and $\mathbb E Z^3=x^3+6kx+6T$, we obtain
$$
 T\ge kx(w-1)/3,\qquad w=2k/x^2\ge0.
$$
Substitute $g$ as above, $k=x^2w/2$ and $T=kx(w-1)/3$ into $576q^3 R$. For each of the sixteen mode choices the result is a polynomial with nonnegative coefficients and strictly positive constant in $x-5/2,L-2,q-1,w$. This finite arithmetic assertion is certified by [local.py](local.py). It forms the rational Laurent polynomials, checks the slope identity, verifies that no negative powers remain and translates each variable by the binomial theorem. Across the sixteen polynomials all 5,392 nonzero coefficients are positive. Thus $R>0$ throughout this case.

### When $L=1$

Substitute $g'=t'+3/2$, $g=g'+q+1$, $x=q(q/2+g')+e-d$. The same certificate verifies the following smaller polynomial inequalities.

* $\Delta$ has nonnegative coefficients and positive constant in $q-1,t'-j,k$.
* $A-\Delta$ is independent of $k$. It has nonnegative coefficients and positive constant both in $q-6,t'-j$ and in $q-1,t'-8$.

This leaves $1\le q\le5$, $j\le t'\le7$. Keep only legal final shifts with $x\ge5/2+d$. The only nonpositive gaps occur for $(d,e,i,j)=(1,0,1,0)$ and $(q,t')=(2,0),(3,0)$, with gaps $-3,-2$ respectively. Since $A=xp>3$, either $0<\Delta<A$ or $A<\Delta<2A$. This contradicts (4) and completes the proof.

The [certificate output](local.txt) includes 624 direct comparisons of (3) against exponent lists. The proof for unbounded parameters uses the polynomial signs, independently of that sample.

## 4. Restrictions on all longer competitors

Here is a useful general form of Section 2. For two histories with equal count and variance let $B\le C$ be their counts immediately before the last step. Let $p$ be the final count divided by $C$. Suppose the history with parent count $C$ has at least two operations, and call its penultimate step's count ratio $y$. Then
$$
 C/B<\sqrt{12},\qquad C/B<5/2\quad\text{if }y<7/2 .
$$
Indeed the first variance is at least $((Cp/B)^2-1)/12$, while the second is at most $p(p-1)$. For $y<7/2$ with a nonempty prefix before the penultimate step, the small-ratio calculation of Section 2 gives the sharper upper bound $25p^2/48-1/12$. If the penultimate step is initial and $y<7/2$, its output mean is $5/2,3$ or $10/3$. The same calculation still works except that the bound $16/225$ must become $4/49$ (since now $p\ge7/2$ when $i=1$), and $1/12+3/16+4/49+5/32<25/48$.

In particular consider a continuation of length one and one of length at least three from a nonempty prefix. The parent count ratio is at least $(5/2)^2$, impossible. The empty-prefix case for one step follows from [rigidity.md, Section 5](rigidity.md#5-consequences-against-deeper-competitors).

Now compare a continuation of length two with one of length at least three from a nonempty prefix. Suppose the longer starts with a shift at least as large. Its first count is at least the other first count. Every subsequent ratio is at least $5/2$. Thus the longer history has the larger parent count $C$, with $C/B\ge5/2$ and $y\le C/B<\sqrt{12}<7/2$. The sharper bound gives a contradiction. In particular a two-step continuation starting at shift zero is determined against **every** continuation of the same prefix.
