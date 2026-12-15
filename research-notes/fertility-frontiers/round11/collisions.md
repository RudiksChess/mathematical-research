# A linear collision term and exact tests for pairs of histories

Use the histories and unit-record census $C(Y)$ in [round 10](../round10/testable.md). Write $C_{\le2}(Y)$ for the restriction to histories of one or two operations, counting the initial operation. Then
$$
 C_{\le2}(Y)=Y/4+O(Y^{3/4+o(1)}),\qquad
 C(Y)\ge\left(\frac14+\frac{108}{185\cdot4899}\right)Y-O(1).
 \tag{1}
$$
In particular a linear upper bound, if true, has the correct order. The unrestricted upper bound remains open. We also give an exact divisor test for any two prefixes and isolate a class of swaps where only permanent coincidences can occur.

## 1. Two fixed prefixes

Set $z=(1-u)^{-1}$, $A(f)=z^2(f(z)-f(1))/(z-1)$ and $B(f)=A(f)+z(z-1)f$. The modes $d=0,1$ mean $A,B$, respectively. Apply the chosen operator to $z^s P$ where $P=b+Du+Eu^2+\cdots$. The first two coefficients of the result are
$$
 a=D+bs,\qquad D_a=\frac{a^2}{2b}+\frac{3a}{2}+K_d(P),\qquad
 K_d(P)=E-\frac{D(D+b)}{2b}+db.
 \tag{2}
$$
This follows by expanding the shift through degree two, then using the lift. The initial operation is included by taking $P=1$, with $s\ge2+d$. At later steps $s$ is zero or at least two for $A$, and positive for $B$.

Fix two prefixes and two final modes, with data denoted by primes for the second history. Put
$$
 N=2bK_d(P),\quad g=(b,b'),\quad c=b/g,\quad c'=b'/g,\quad J=c'N-cN'.
$$
For a common possible $a$ (so that both shifts in (2) are integral and allowed), the two records agree exactly when
$$
 a\mid J,\qquad 2gcc'\mid a(c'-c)+J/a. \tag{3}
$$
Indeed subtract the formulas in (2) and divide by $a$. Check the unit condition separately on either record. Thus for $J\ne0$ the number of hits is bounded by the number of divisors of $|J|$. For $J=0$, the extra congruence just asks that $a$ be a multiple of $2gcc'/\gcd(2gcc',c'-c)$. Subject to the shift conditions, this gives an arithmetic progression or the empty set before testing units.

We use the elementary bound that a nonzero integer of size $Y^{O(1)}$ has $Y^{o(1)}$ positive divisors. Indeed for any fixed $\eta>0$, $e+1\le p^{\eta e}$ for all sufficiently large primes and all $e\ge0$, and a constant per smaller prime suffices.

## 2. One or two operations

At one operation the count is $a$ and the binary sum is $a(a+3)/2+d$. The modes give distinct residues. The ordinary mode is a unit only at $a=2$, which no two-operation history reaches. The double mode survives exactly at odd $a$ and multiples of four within its range.

For a two-operation history denote the initial exponent by $k$, initial mode by $\epsilon$ and final mode by $d$. Put $P=A(z^k)$ or $B(z^k)$ accordingly. Its exponents are $2,\ldots,k+1$, except that $B$ moves the highest one up by one. Thus
$$
 b=k,\qquad D=k(k+3)/2+\epsilon,\qquad
 K_d(P)=(k^3-k)/24+\epsilon(k^2-1)/(2k)+dk.
 \tag{4}
$$
For example $K_0$ is $k/2$ times the variance of those exponents. Always $k\le\sqrt{2Y}$ since $a\ge D$.

Against a surviving one-operation history, (3) with $J=0$ requires $K_d(P)=1$. The only possibility is $(k,\epsilon,d)=(3,0,0)$. In this case $a=9+3s$ and the binary sums differ by $a^2/3$, a multiple of $a$. The common record is a unit when $a$ is odd or divisible by four. The exclusion $s=1$ costs just one count. These pairs give $Y/4+O(1)$ collisions, and all remaining one-versus-two pairs contribute $O(Y^{1/2+o(1)})$ by (3).

For two distinct two-operation histories the only tie in (4) between different triples is
$$
 (7,0,1),\quad (8,0,0),\qquad K_d=21 .
$$
Indeed for $k\ge12$ even the largest value at $k$ is less than the smallest at $k+1$, since $k(k+1)/8>k+(k^2-1)/(2k)$. The four choices at fixed $k$ are distinct. Direct substitution for $2\le k\le12$ gives the displayed tie, with the check included in [collisions.py](collisions.py). It is impossible in (3) since $112\mid a$ would be required while $a\equiv44\bmod8$. Equal triples would give identical histories at fixed $a$. Every pair of triples therefore contributes at most $Y^{o(1)}$ hits.

We next reduce the number of pairs to check. Write
$$
 u_k=2(a-\epsilon)/k\in\mathbb Z,\qquad q=12\epsilon+24d-1.
$$
Equation (2) gives
$$
 24D_a\equiv k^3+qk+6\epsilon u_k\pmod a .
 \tag{5}
$$
Indeed the omitted term $12(a^2-\epsilon)/k$ equals $6u_k(a+\epsilon)$. This necessary congruence does not involve modular division.

**At least one ordinary initial mode.** Take $\epsilon=0$. Then $k\mid 2a$. Equating (5) for the two histories, multiplying by $2k'$ and reducing modulo $k$ gives
$$
 k\mid 2(k'^4+q'k'^2-12\epsilon').
$$
The right side is nonzero for the allowed $k'$. For each $k'$ this leaves only $Y^{o(1)}$ choices of $k$, so the total contribution is $O(Y^{1/2+o(1)})$.

**Both initial modes double.** Write $k=gx$, $k'=gy$ with $x\le y$ coprime and $2(a-1)=gxyt$. If $y\le Y^{1/4}$, each $y$ allows at most $y$ choices of $x$ and $\sqrt{2Y}/y$ choices of $g$. This costs $O(Y^{3/4+o(1)})$ hits by (3). For $y>Y^{1/4}$ set $r=gxt\le2Y^{3/4}$. There are $O(Y^{3/4+o(1)})$ triples $(g,x,t)$ by divisor counting. The difference of (5) reads
$$
 a\mid g^3(x^3-y^3)+(gq-6t)x-(gq'-6t)y .
$$
Multiplying by $r^3$ and using $ry\equiv-2\bmod a$ gives
$$
 a\mid R=r^3\big(g^3x^3+(gq-6t)x\big)+8g^3+2r^2(gq'-6t).
$$
When $R\ne0$, each triple therefore gives $Y^{o(1)}$ choices of $a$ and hence $y$. When $R=0$, divide by $g^2$ and reduce modulo $x^2$ to get $x^2\mid8g$. For each $g\le\sqrt{2Y}$ this leaves $Y^{o(1)}$ choices of $x$ and at most $\sqrt{2Y}/g$ choices of $y$. Summing over $g$ and applying (3) to the pairs costs $O(Y^{1/2+o(1)})$. This proves the first assertion of (1).

## 3. A log-concavity bound for arbitrary paths

Every nonempty path polynomial $P$ has log-concave coefficients in $u$, as does $P/z$. To see this, write $K=z-1+z^{-1}=1+u^2 z$. Each new polynomial divided by $z$ is obtained by dropping the constant term and shifting down one power of $u$ in
$$
 z^{s+1}K^d(P/z).
$$
The initial operation uses $z^s K^d$ instead. Powers of $z$ have log-concave coefficients, and a factor $K$ always comes with at least $z^2$. The coefficients of $z^2K$ are $1+j(j+1)/2$, log-concave since the adjacent determinant at $j\ge1$ is $j(j+1)/2-1$. All factors have positive coefficients. Convolution preserves log-concavity here because the upper triangular Toeplitz matrix of a positive log-concave sequence has nonnegative minors of order two by monotonicity of the successive ratios. Matrix multiplication represents convolution, so the two-row Cauchy–Binet formula proves the assertion. Dropping an initial entry preserves log-concavity. In particular
$$
 P(0)\,[u^2]P\le ([u]P)^2
$$
where evaluation at zero in this display means $u=0$.

## 4. Interchanging two modes

Let $P$ be any common prefix, including the empty prefix $1$, and take shifts $s,t$ for which both paths below are legal. Thus $s,t\ge2$, and $s\ge3$ for the empty prefix. Put
$$
 V=B(z^t A(z^sP)),\qquad V'=A(z^t B(z^sP)),\qquad r=P(1)
$$
where $P(1)$ means evaluation in $z$. Then
$$
 V'-V=r z^{t+3}. \tag{6}
$$
Indeed $B-A$ multiplies by $z(z-1)$, so the two cross terms leave exactly the subtracted constant in $A(z^s P)$.

Let $b=V(1)$, $b'=b+r$, $D=[u]V$ and $h=D-(t+3)b$. Append last steps with modes $i,i'$, respectively, and shifts chosen to give the same count $a$. Put $L=\operatorname{lcm}(b,b')$, so $a=h+jL$ for a positive integer $j$. Before the unit check, the records coincide exactly when
$$
 j(r/g)h=2(i'b'-ib),\qquad 2\mid jr/g,\qquad g=\gcd(b,b'). \tag{7}
$$
In particular two ordinary final steps require $h=0$, in which case only the parity test remains. Any other mode pair has at most one solution in $j$.

To prove this, adding the monomial in (6) changes the unadjusted variance term by
$$
 K_0(V')-K_0(V)=\frac{r h^2}{2bb'} .
$$
Put $q=i'b'-ib$. The difference of binary sums divided by $a$ is
$$
 -\frac{r(a^2-h^2)}{2bb'a}+\frac q a
 =-\frac{jr}{2g}+\frac{2q-j(r/g)h}{2a}.
$$
Write $A(z^sP)=c+du+eu^2+\cdots$ and $m=d/c$. Here $c\ge3r$ since the shifted mean is at least three, and $m\ge3$ by the [mean inequality for a lift](../round10/polynomials.md#the-family). Direct expansion gives
$$
 b=c(m+t),\qquad h=e-2d+c-ct(t+3)/2 .
$$
Log-concavity and the exponent variance give
$$
 (m-1)(m-2)/2\le(e-2d+c)/c\le(m-1)^2.
$$
Also $D/b\ge(m+t+3)/2\ge4$ by the mean inequality, and $D'/b'=(D+(t+3)r)/(b+r)\ge4$. Since $a\ge\max(D,D')$, this yields $|h|<a$ and $2|q|/a\le1/2$. For $h\ge0$ we have $h<c(m+t)^2$, while for $h<0$ we have $|h|\le ct(t+3)/2<c(m+t)^2/2$. In both cases
$$
 \frac{jr|h|}{ga}=\frac{r|h|}{bb'}\left|1-\frac h a\right|<\frac r c\le\frac13.
$$
Thus $|2q-j(r/g)h|/a<1$. When the difference of binary sums divided by $a$ is integral, this last ratio must be an integer and hence vanish. Substitution proves (7).

For instance take $P=A(z^2)$, $s=3$, $t=2$. Then $b=69$, $b'=71$, $h=0$, and $K_0(V)=K_0(V')=185$. At $a=4899j$ the ordinary shifts $a/b-5$ and $a/b'-5$ are allowed. The common residue is $185$ for odd $j$ and $185+a/2$ for even $j$. It is a unit exactly when $(j,185)=1$ and $j\not\equiv2\bmod4$, since $4899$ is coprime to $185$. These additional pairs have density $108/(185\cdot4899)$ and are disjoint as history pairs from those in Section 2. This proves the lower bound in (1).

## Checks and scope

Run [collisions.py](collisions.py) with Python 3. It checks the depth-two census through 65,536, the arithmetic restrictions above, 19,375 swapped pairs and the explicit collision at 4,899. The [recorded results](collisions.txt) give 16,382 forced pairs and 480 others at 65,536. The test covers a finite sample. Neither the formulas for individual prefix pairs nor the depth-two asymptotic control the total over all depths.
