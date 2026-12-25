# Sixteen ordinary branches at every power of five

Research draft for Rudik Rompich, developed by OpenAI Codex. This note extends the [image modulo 25](branch-image.md) to all powers of five in degree four. The proof uses four small derivative calculations. [An optional Python check](branch_five_local.py) tests these calculations, exhausts the initial lifting states, and constructs sample words' parameters. The result is a written proof pending independent review.

## Statement

Work in the [standard family](branch-higher.md#1-a-boundary-for-the-standard-family), through degree four, with $X=z-1=u/(1-u)$, $z=1+X$, $K=1+X^2/(1+X)$ and
$$
 P_q=z^2\frac{z^{(q-1)/2}+z^{(q+1)/2}-2}{X},\qquad
 F=z^{3r+s}K^j\prod_{i=1}^r P_{q_i}.
$$
Require odd $q_i\ge9$, $s\ge2$, $0\le j\le\min(c,r)$, and $5\nmid H=F(0)$. Write $w_i=[X^i]XF'/F$ and $L_i=w_i-(-1)^{i-1}w_1$. For a 5-adic unit $H$, put
$$
 h(H)=\frac{H^4-1}{5},\qquad U(F)=L_4-h(H)-4L_2-3L_3.
$$

**Theorem.** Let $e\ge2$ and $r\ge16$. A prescribed five-coefficient tuple modulo $5^e$ is attainable with a fixed $j$ exactly when
$$
 U(F)\equiv3j\pmod5.
$$
Here $U\bmod5$ only needs $H\bmod25$. At $e=1$ every tuple with unit constant is attainable with any permitted $j$. Sixteen is optimal simultaneously over all powers even for unlimited budgets. In particular, for $e\ge2$ and budget at least four, the exact universal length at $5^e$ is sixteen. Smaller budgets can never give universality there.

The substitution between $X$ and $u$ is invertible and preserves reduction, so the statement holds in either variable. The conclusion is local to powers of five.

## Ordinary donor coordinates

Multiplication adds the $w_i$ and $L_i$. Padding by $z$ adds one to $w_1$ and leaves every $L_i$ unchanged. For any unit $H$, the coordinates $(w_1,L_2,L_3,L_4)$ determine the other four coefficients successively, because each $i=1,2,3,4$ is a unit. The correction $K$ has $(L_2,L_3,L_4)=(2,-3,2)$, so $U(K)=3$. It suffices to realize uncorrected targets with $5\mid U$ and then choose the padding.

Take $a(q)=L_2(P_q)$, $b(q)=L_3(P_q)$ and $g(q)=U(P_q)$. We evaluate these using the core $P_q/z^2$, with coefficients
$$
 d_i=\binom{(q-1)/2}{i+1}+\binom{(q+1)/2}{i+1},
 \qquad w_i=\frac{i d_i-\sum_{k=1}^{i-1}d_{i-k}w_k}{q}.
$$
For intermediate evaluations $q$ can be any 5-adic unit, including even or negative integers, by using the rational binomial polynomials.

**Cancellation.** All three functions $a,b,g$ are Laurent polynomials over $\mathbb Z_{(5)}$. This is clear through degree three. Write $t=(q-1)/2$. After multiplication by five the only possible denominator issue in degree four is removed, and coefficientwise modulo five
$$
 5d_4\equiv-\big(t^5-t+(t+1)^5-(t+1)\big)\equiv-(q^5-q).
$$
Indeed $4!\equiv-1$ and $\prod_{i=0}^4(t-i)\equiv t^5-t$. Thus $5L_4\equiv4(5d_4)/q\equiv q^4-1$, proving the cancellation in $g$. This step allows ordinary Taylor expansion for $g$ without losing a digit.

Put $D=q\,d/dq$. The following entries come from the displayed recurrence. Values in the $a,b$ columns are modulo 25 and the remaining entries are modulo five.

| $q$ | $h(q)$ | $a$ | $b$ | $g/5$ | $Da$ | $Db$ | $Dg$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $1$ | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| $-1$ | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| $2$ | 3 | 13 | 0 | 0 | 4 | 2 | 1 |
| $3$ | 1 | 3 | 21 | 1 | 4 | 1 | 1 |

For example $(a,b,g)(2)=(7/64,-75/512,-11625/4096)$ and $(a,b,g)(3)=(2/9,-8/27,-1270/81)$. A short check of each derivative is $Df(q)\equiv(f(6q)-f(q))/5\pmod5$. In particular $g$ vanishes modulo five on all units.

For the product of ordinary factors, write $P=\prod q_i$ and $a=\sum a(q_i)$, $b=\sum b(q_i)$. Its $U$ is
$$
 U=\sum g(q_i)+\sum h(q_i)-h(P).
$$
Since $h(xy)=h(x)+h(y)+5h(x)h(y)$, we have $U\equiv0\pmod5$. This proves necessity.

## A regular initial representation

Take a target $(H,a_*,b_*,U_*)$ over the 5-adic integers with $H$ a unit and $5\mid U_*$. We first match all four coordinates modulo 25. Their reductions are independent apart from $5\mid U_*$. In particular the target $U_*\bmod25$ uses $H\bmod125$.

Choose counts $n_2,n_3\in\{1,2,3,4,5\}$ with
$$
 3(n_2+n_3)\equiv a_*,\qquad n_3\equiv b_*\pmod5.
$$
Since 2 and 3 are nonsquares, if necessary increase $n_2$ by five to make $H/(2^{n_2}3^{n_3})$ a square modulo five. The sum is at most fifteen. Fill the remaining slots to reach sixteen with $1$, changing at most one to $-1$ to match $H\bmod5$ exactly. Write these representatives as $\epsilon_i$. All three types $\{1,-1\},\{2\},\{3\}$ occur. At least five representatives are identical, since at most one is $-1$.

Now put $q_i=\epsilon_i(1+5t_i)$ with $t_i\in\mathbb F_5$ represented by integers. The next digits of $P,a,b$ are set by the sums of the $t_i$ in the three types. After dividing the product change by $\prod\epsilon_i$, the three columns are
$$
 (1,1,1)^t,\quad (1,4,2)^t,\quad (1,4,1)^t.
$$
They are independent modulo five. Solve for the three sums, and distribute them so four of the five identical representatives have $t_i=0$. The fifth can absorb any remaining sum.

For the fourth coordinate introduce
$$
 V=U/5+h(P)^2/2\pmod5 .
$$
Expanding $h(P)$ modulo 25 gives $V=\sum_i (g(q_i)/5+h(q_i)^2/2)\pmod5$. For each fixed representative $\epsilon$, the contribution is the quadratic
$$
 g(\epsilon)/5+tDg(\epsilon)+(h(\epsilon)+4t)^2/2\pmod5.
$$
Change the four zero digits to $x,-x,y,-y$. The first three coordinates stay fixed modulo 25, and $V$ changes by $16(x^2+y^2)=x^2+y^2\bmod5$. Every residue occurs with $(x,y)\ne(0,0)$, including zero from $(1,2)$. Thus one matches $V$ and hence $U$ modulo 25 with at least two different digits on identical representatives.

## Lifting with full rank

Suppose $P,a,b,U$ match the target modulo $5^n$, $n\ge2$. Replace each $q_i$ by $q_i(1+5^n t_i)$. The four changes, divided by $5^n$ with the first also divided by $P$, have columns modulo five
$$
 \begin{pmatrix}
 1\\ Da(q_i)\\ Db(q_i)\\ Dg(q_i)+4h(q_i)-4h(P)
 \end{pmatrix}.
$$
For the last row use $U=\sum g+\sum h-h(P)$. The linear term from the last two summands gives $4(q_i^4-P^4)/5=4(h(q_i)-h(P))$. Higher terms before division by $5^n$ lie in $5^{2n-1}\mathbb Z_5\subseteq5^{n+1}\mathbb Z_5$. The three initial types give rank three in the first three rows. Two identical representatives with distinct first digits have the same first three entries and fourth entries differing by $16(t_i^{\rm old}-t_j^{\rm old})\not\equiv0\pmod5$. This proves rank four, which persists because all $q_i\bmod25$ stay fixed. The four next digits can therefore be set at every step.

Lift any desired coefficient target to the 5-adic integers. For $e=1$ the choice of $H$ above the prescribed residue can force any necessary value of $h(H)\bmod5$, since $h(H(1+5t))\equiv h(H)+4t\pmod5$. For $e\ge2$ use the assumed congruence. Divide the lifted target by $K^j$ to obtain the ordinary case. To recover the target through degree four modulo $5^e$, match $P,a,b,U$ modulo $5^{e+1}$, so $h(P)$ is correct modulo $5^e$. Choose odd representatives $q_i\ge9$ in their classes modulo $5^{e+1}$, and choose $s\ge2$ to set $w_1$. More factors may be included using the local identity $q=1$ and changing padding.

## Why fifteen fail, with no search

Take the target $3+10X^2+15X^3+7X^4\bmod25$. It has $H=3$, $w_1=0$, $(L_2,L_3,L_4)=(15,15,1)$, hence $U\equiv0\bmod5$. At length fifteen one must take $j=5k$ with $0\le k\le3$. Removing the corrections requires ordinary sums
$$
 a\equiv b\equiv 15-10k\pmod{25}.
$$
In particular the numbers of type 2 and 3 factors are $5n$ and $5m$ by the first two congruences in the initial construction. The product is a nonsquare, so $n+m$ is either 1 or 3. Let $T_1,T_2,T_3$ be the three sums of first digits in $q_i=\epsilon_i(1+5t_i)\bmod25$, grouping both signs of 1 in type 1. The $h$ congruence gives $4(T_1+T_2+T_3)=h(3)=1\bmod5$. The table yields
$$
 a/5=3(n+m)+T_1+4T_2+4T_3,\qquad
 b/5=m+T_1+2T_2+T_3\pmod5.
$$
If $n+m=3$, then $T_1=0$ and $a/5=9+16=0\bmod5$. If $n+m=1$, either $n=1$ and $T_3=0$, or $m=1$ and $T_2=0$. Equating the two displayed expressions forces the sole nonsquare type's digit sum to equal 1 in either case. Hence $T_1=3$ and $a/5=3+3+4=0\bmod5$. But $3-2k$ is nonzero for all four candidate $k$. This proves the exclusion. Reduction and the local identity extend it to all $e\ge2$ and all smaller lengths.

## Reproduction

Run from the repository root with Python 3.9 or later.

    python3 -EB literature/branch_five_local.py | diff -u literature/branch_five_local.txt -
