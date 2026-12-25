# The sharp seven-adic obstruction with a fixed correction class

Research draft for Rudik Rompich, developed with OpenAI Codex. This is a written proof with a reproducible finite cross-check. It treats the formal branch family, without claiming a result for unrestricted words.

## Result and the role of five

Use the variables of the [higher-order study](branch-higher.md#3-obstructions-at-the-next-two-orders). Write $X=z-1$, $H=F(0)$, $w_i=[X^i]XF'/F$ and $L_i=w_i-(-1)^{i-1}w_1$. Through degree four over any modulus coprime to six, these data $(H,L_2,L_3,L_4)$ determine a five-coefficient record with unit constant up to padding. Indeed $w_i$ determines the next coefficient given the earlier ones, since $i=1,2,3,4$ are units. Multiplication by $z=1+X$ preserves the data and increments $w_1$ by one.

For every power of seven introduce
$$
 J=L_2+4L_3+2L_4,\qquad
 Y=(H,L_2,L_3,J).
$$
The new coordinates are invertible. Records multiply in the first coordinate and add in the other three, so we write $Y+Y'$ for this group law. The correction $K=1+X^2/(1+X)$ has record $k=(1,2,-3,-6)$.

Five forces a correction class. In the notation of the higher-order study $A=3j\bmod 5$ at modulus 25. In particular $1+3X^4$ has $A=2$, forcing $j\equiv4\pmod 5$. Write $j=j_0+5\ell$, $0\le j_0\le4$. At seven subtract $j_0k$ from the target. The remaining allowed translations are $5\ell k$. For a budget $c\ge4$, the worst case over $j_0$ allows $0\le\ell\le\lfloor(\min(c,r)-4)/5\rfloor$.

**Seven-adic theorem.** For $0\le m\le10$, to obtain every $Y$ at every power of seven, allowing additions $5\ell k$ with $0\le\ell\le m$, the following lengths $r$ suffice.

| $m$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $r$ | 84 | 80 | 77 | 74 | 71 | 68 | 65 | 62 | 59 | 56 | 54 |

The first ten lengths are minimal. The last is also minimal under the original requirement $j=4+5\ell\le r$. Thus the five-coefficient problem over all admissible moduli has the lower bound
$$
 R_4(c)\ \ge\ \begin{cases}
 \infty & 0\le c\le3,\\
 84 &4\le c\le8,\\
 83-3\lfloor(c-4)/5\rfloor &9\le c\le53,\\
 54 & c\ge54 .
 \end{cases}
$$
The [global argument](branch-global.md) supplies the complementary cases. For equality it suffices that every admissible residual target at five be attainable with 54 ordinary donors, and that 54 ordinary donors cover every target at all powers of primes above seven. The choice of $j_0$ at five is then retained, since $5\ell$ further corrections do not change $A$. The single $j$ selected at seven works at the remaining primes. Neutral donors extend a solution to greater lengths.

## Donor arithmetic

Ignore the padding factor $z^2$ in $P_q$. The coefficients in $X$ of the remaining core are $a_i=\binom{(q-1)/2}{i+1}+\binom{(q+1)/2}{i+1}$. Thus $a_0=q$, and $w_i=(i a_i-\sum_{h=1}^{i-1}a_{i-h}w_h)/q$. Substitution gives
$$
 \begin{aligned}
 48L_2 &=q^2+2-3q^{-2},\\
 64L_3 &=-2q^2+q-4-2q^{-1}+6q^{-2}+q^{-3},\\
 5760J &=-q^4-160q^2-394+600q^{-2}-45q^{-4}.
 \end{aligned}
$$
These Laurent polynomials are integral on the seven-adic units. Let $a$ denote the signed representative in $\{\pm1,\pm2,\pm3\}$ of a unit modulo seven. The following table gives the normalized additive coordinates modulo 49, the slopes $v(a)=(1,aL'_2(a),aL'_3(a))$ modulo seven, and a second derivative modulo seven. In every row $aJ'(a)=0\bmod 7$.

| $a$ | $L_2$ | $L_3$ | $J$ | $v(a)$ | $a^2J''(a)/2$ |
|---:|---:|---:|---:|---|---:|
| 1 | 0 | 0 | 0 | $(1,6,5)$ | 6 |
| $-1$ | 0 | 0 | 0 | $(1,6,5)$ | 6 |
| 2 | 7 | 30 | 37 | $(1,1,2)$ | 0 |
| $-2$ | 7 | 47 | 37 | $(1,1,2)$ | 0 |
| 3 | 22 | 36 | 39 | $(1,0,2)$ | 1 |
| $-3$ | 22 | 45 | 39 | $(1,0,5)$ | 1 |

The equality $aJ'(a)=0\bmod7$ makes $J(q)\bmod49$ depend only on $q\bmod7$. Hence the first three coordinates modulo seven together with $J\bmod49$ depend only on the six signed residue counts. Call this the projection. Every choice of these four components is a legitimate projected target.

## Lifting the projection

Call a tuple good if it uses at least three distinct slopes in the table and contains four copies of one signed representative $a\in\{1,-1,3,-3\}$. Every three different slope columns are independent. A good tuple realizes every target over every power of seven above its projection, keeping all corrections fixed.

To prove this, lift the target arbitrarily to the seven-adics after removing the corrections. Set $q_i=a_i(1+7t_i)$, with $a_i$ now denoting signed representatives, and write $H_0=\prod a_i$. For the four output functions take the changes from the initial tuple in $H/H_0,L_2,L_3,J$, divided respectively by $7,7,7,49$. These are integral functions of the $t_i$ with convergent integral power series, by expanding inverse powers of $1+7t_i$ and using $7\mid a_iJ'(a_i)$. Their reductions modulo seven are
$$
 \sum_i v(a_i)t_i,\qquad
 \sum_i\big(\alpha_i t_i+\beta_i t_i^2\big),
 \quad
 \alpha_i=a_iJ'(a_i)/7,\quad \beta_i=a_i^2J''(a_i)/2.
$$
Fix the sum of the variables in each signed residue class to solve the first three equations, using the three independent slopes. Leave four equal representatives free with fixed total $s$, fixing all other variables. For these four put $t_i=s/4+u_i$, where $\sum u_i=0$. Their quadratic contribution varies by $\beta\sum u_i^2$ with $\beta\ne0$. For a nonzero requested sum of squares use $(u,-u,v,-v)$, since the squares modulo seven are $0,1,2,4$ and two squares sum to every residue. For zero use $(0,1,2,4)$. Each choice is nonconstant. Thus the fourth row of the derivative is nonconstant on these four columns, while each of the first three rows is constant there. The derivative has rank four.

One now lifts all four normalized equations a digit at a time. At step $n\ge1$, replacing $t$ by $t+7^n b$ changes the outputs by $7^n$ times the derivative applied to $b$ modulo $7^{n+1}$. Rank four gives any requested next digits. This proves the lifting assertion, including targets with fewer than two initial digits by arbitrary extension.

## The two-count reduction

Let $b$ count representatives $\pm2$, $d$ count $\pm3$, and $a=r-b-d$ count $\pm1$. Define $D=d+3\ell$. In the quotient $\mathbb F_7^\times/\{\pm1\}$ the element 2 has order three and $3=-2^2$. Let $h\in\mathbb Z/3$ satisfy $H=\pm2^h\bmod7$. The required relations are
$$
 L_2\equiv D\pmod7,\qquad
 h\equiv b+2D\pmod3,\qquad
 J\equiv37b+39D\pmod{49}.
$$
The last uses $39\cdot3\equiv-30\bmod49$, the correction from $5k$. Put $T=b+2D$. Then $J=37T-35D\bmod49$, so $D\bmod7$ and $T\bmod147$ are prescribed exactly, since 37 is invertible modulo 49.

We first record two sufficient sign rules.

1. Suppose $a\ge1$, $b\ge1$, $d\ge1$, $b+d\ge6$, and either $a\ge5$ or $d\ge7$. The $L_3$ values for $\pm2$ are $2,-2$ and for $\pm3$ are $1,3$ modulo seven. By varying their signs independently all sums occur. Indeed the two progressions have sizes $\min(7,b+1)$ and $\min(7,d+1)$, which add to at least eight, so one meets any reflected translate of the other. Use the sign of a unit representative $\pm1$ to set the product. The signs of the $a$ representatives can be chosen with at most one negative sign. There are then four identical representatives in the first class if $a\ge5$, or among $\pm3$ if $d\ge7$. The three classes supply three slopes. If $b=0$ the same argument works for $d\ge8$, using both signs of 3 with the count of positives between $1$ and $d-1$.
2. Suppose $a=0$, $b\ge1$ and $d\ge15$. Fix the signs of the $\pm2$ terms. Use both signs of 3 and vary their positive count from $1$ to $d-1$. Each sum modulo seven has two choices of opposite parity since this interval contains fourteen consecutive integers. Hence one can set the product sign too. This tuple is good using the slope of $\pm2$ and the two slopes of $\pm3$.

These sign rules concern the uncorrected sum after subtracting $5\ell k$.

## A constructive upper bound

Choose $0\le T\le146$ in the prescribed class. There is a unique $0\le b\le13$ with $b\equiv T-2L_2\pmod{14}$, using any lift of $L_2\bmod7$. Set $D=(T-b)/2$. Here $-6\le D\le73$ and $b+D\le79$.

**Ordinary range.** Suppose first that $b,D\ge1$ and $b+D\ge6$, or that $b=0$ and $D\ge8$. If $D\ge3m+8$, choose $\ell=m$. Then $d\ge8$ and $a=r-b-D+3m\ge4$. Otherwise choose $\ell=0$. Then $d=D$ and $b+d\le13+3m+7\le50$, so $a\ge4$. When $d<7$, in fact $a\ge54-13-6=35$. The first sign rule applies in both cases.

**Short initial counts.** Apart from $(b,D)=(0,7)$, the remaining pairs satisfy $D\le0$, or $b+D\le5$, or $b=0$ and $D\le6$. Replace $T$ by $T+147$ using
$$
 (b',D')=
 \begin{cases}
 (b+7,D+70)& b\le6,\\
 (b-7,D+77)& b\ge7.
 \end{cases}
$$
These replacements preserve the prescribed residues. In the first case $b+D\le6$ and in the second $D\le0$. Thus $b'+D'\le83$, with $b'+D'\le77$ when $b'=0$. Take $\ell=m$, $d'=D'-3m\ge34$ and $a'=r-b'-d'\ge0$. If $a'=0$, then $b'>0$ and the second sign rule applies. Otherwise the first applies.

**Exceptional pair.** For $(0,7)$ and $m=0$ or $10$ use $(b',D')=(7,77)$, $\ell=m$. Here $a'=0$ and $d'\ge47$, so the second sign rule applies. For $1\le m\le9$ keep $(0,7)$ and try $\ell=0$. Seven copies of $\pm3$ using both signs give every nonzero residue of $L_3$ since the sum with $i$ positive signs is $21-2i$ for $1\le i\le6$. For zero use $\ell=1$, $d=4$, with two signs of each kind. Their $L_3$ sum plus the correction is $8-15=-7$. In both instances $a\ge49$, so one can arrange the product sign and four equal unit representatives. This completes the upper bound by lifting.

## Sharp lower bounds already modulo 49

To force the most restricted class of corrections, pair each target below with $1+3X^4\bmod25$ by CRT. At seven the listed targets are residual, so add $4k$ to obtain the actual local record. A prescribed $Y$ determines a legitimate raw target by setting $w_1=0$ and using the triangular recurrence. Length is monotone because $q=1$ is neutral up to padding and has admissible odd representatives at finite precision.

**Budgets 9 through 53 and the unrestricted lower bound.** For $1\le m\le9$ take $r=82-3m$, and for the unrestricted case take $r=53$, which forces $\ell\le9$ by $4+5\ell\le r$. In all these cases $b+D\le82$. Prescribe $Y=(1,0,7,26)$ modulo 49. Then $D\equiv0\bmod7$ and $T\equiv6\bmod147$. Since $T\le164$, the only possibilities are 6 and 153. For 153 the bound $153-D=b+D\le82$ implies $71\le D\le76$, excluding multiples of seven. For 6 we must have $D=0$, $b=6$, $\ell=0$. The $L_3$ condition modulo seven forces three representatives of each sign among $\pm2$. For $\pm1,\pm2$ the slope of $L_3-2L_2$ vanishes modulo seven. Hence its sum is fixed modulo 49, equal to $3(30+47)-2\cdot6\cdot7=147\equiv0$. The target requires 7. This is impossible.

**Budgets 4 through 8.** Here $\ell=0$. At length 83 prescribe $Y=(3,0,14,28)$ modulo 49. Then $D\equiv0\bmod7$ and $T\equiv14\bmod147$. The possibility $T=161$ requires $78\le D\le80$, again impossible. For $T=14$ either $(b,d)=(14,0)$ or $(0,7)$. In the first case $L_3\bmod7$ forces the positive count of 2 to be 0, 7 or 14. The sum of $L_3-2L_2$ is fixed modulo 49, taking the values 21, 0 or 28 respectively. All differ from 14.

In the second case all seven representatives of $\pm3$ have the same sign. The initial product of the signed representatives is forced to equal $3^7=31\bmod49$, since its sign must give $3\bmod7$. Write the lifts as $q_i=a_i(1+7t_i)$, with $u,v$ the respective sums of $t_i$ on $\pm1$ and $\pm3$ modulo seven. The product equation gives $u+v=1$ since $3/31=8\bmod49$. The initial $L_2$ sum is $7\cdot22=7\bmod49$ and its change is $-7u$, so $u=1$, $v=0$. The initial $L_3$ sum is 7 or 21, and its change is $-14$. Neither result equals 14 modulo 49. This proves the final obstruction.

## Reproduction

The proof above uses only the six-row donor table and elementary arithmetic. The companion script independently checks the polynomial identities, derivative values, all projection classes, and the omitted records modulo 49.

    python3 -EB branch_seven.py | diff -u branch_seven.txt -
