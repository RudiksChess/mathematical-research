# How many middle records fit in a window?

Research draft for Rudik Rompich, developed with OpenAI Codex. This proposed theorem depends on the [prefix upper bound](middle-prefixes.md) and the [word operations in the classification](middle-classification.md). It is an argument on paper, pending independent review.

Fix composite $h>1$. For each admissible list of $c>0$ gaps $(p_j,t_j)$ put
$$
 q=\Omega(h/\prod p_j),\qquad t_*=\sum t_j,\qquad s=c+q-2-t_*.
$$
Thus $s\ge0$ is the unused budget. Let $\kappa(h)$ be the maximum of $2c+s$ over these lists, or zero if none exist. This agrees with the prefix bound. The optimizing list need not be chosen by length alone.

Let $B_h(K,i)$ be the maximum number of distinct vectors of the **highest** $i+1$ coefficients of $C_2(V)$ in a family of 3-uniform words on $K$ labels sharing both complete endpoint polynomials and satisfying
$$
 (T(V),M(V),H(V))=(1,0,h).
$$

**Candidate theorem.** For all sufficiently large $K$, uniformly over $0\le i<3K$,
$$
 B_h(K,i)=\Theta_h\big((i+1)^{\kappa(h)}\big).
$$
The upper bound even allows varying $M$ and varying endpoint polynomials. In particular at $h=6$ there are quadratically many full middle records with all three ordinary counts fixed. At $h=12$ the growth is cubic. The [special case at twelve](middle-twelve.md) spells out the three varying lengths.

The upper bound is the prefix proposition. If no list is available, use the passive construction of the classification for the lower bound one. Fix a nonempty maximizing list for the rest of the proof. We give a separate construction for each window size.

## 1. Reading length parameters

Write $u=1+z$ and work at $r=1/u=0$. For any word $X$ of length $n_X$ put
$$
 R_X=u^{1-n_X} C_2(X;z),\quad z=r^{-1}-1.
$$
This polynomial has constant term one, since all singleton cuts have weight one. For words of equal length, the first index of disagreement between two $R$'s is exactly the first index of disagreement reading the cut coefficients in descending degree. Indeed the change of basis replaces the reversed monomial of index $j$ by $r^j(1-r)^{n_X-1-j}$.

A single join multiplies normalized polynomials. In particular $J_1(X,U_a)$ leaves $R_X$ unchanged, since $U_a$ is a tight word with polynomial $u^{a-1}$. The operation $Q(X)=xXx$ has
$$
 R_{Q(X)}=R_X-M(X)r^{n_X+1}.
$$
At $M(X)>0$ this records a new exponent. In what follows all variable parameters are positive odd lengths. Use disjoint labels for intermediate operations with the indicated relative orders. Every $U_a$ for odd $a$ is a permutation ending in its unique maximum.

For a word $Y$ ending at its unique largest letter $x$ and nonempty $B$ below $x$, write $S(Y,B)=YBxx$, $\beta=M(B)$, $\gamma=[z]C_2(B)$. We use
$$
 C_2(S(Y,B))= z C_2(Y) C_2(Bxx)+\beta (u C_2(Y)-M(Y))/z.       \tag{1}
$$
Indeed separate the cuts after $Y$ from the crossing cuts. The crossing term is the three-slot precursor of $Y$ times $\beta$, as in the [envelope](middle-envelope.md). For $Y=Ax$ the fresh single formula gives the precursor by multiplying $C_2(Y)$ by $u/z$ and discarding its negative term. At $Y=x$ this gives one as required. The endpoint polynomials of $S$ are $u^3 C_1(Y)C_1(B)$ and $z C_3(Y) C_3(Bxx)$.

When $B$ is a fixed retained gap, (1) gives
$$
 R_S = R_Y F_B(r) - \beta M(Y) r^{n_S}/(1-r),\qquad
 F_B = u^{-n_B-2}(z C_2(Bxx)+\beta u/z).
$$
The fixed series $F_B$ has constant one. For any $B$ the fresh pair formula gives
$$
 C_2(Bxx)=u^2(1+z+z^2)C_2(B)/z^2-\beta-(3\beta+\gamma)/z-\beta/z^2.
$$
Consequently an alternative form of (1) is
$$
 R_S=\frac{1-r+r^2}{1-r}R_Y R_B
       -r^{n_B+1}\big(\beta+(\beta+\gamma)r\big) R_Y
       -\beta M(Y)r^{n_S}/(1-r).                              \tag{2}
$$
Both multipliers of the main product are units. In the second term the relevant exponent is $n_B+1$, including the contribution of $z$ in $2+z$.

## 2. Modules used in the construction

* For odd $p$ the fixed tight word $U_{p-1}$ starts from a double letter and uses fresh single joins. Only the variable tight words must be odd permutations. A passive prime block $Z_p=Q(U_{p-1})$ has orders $(0,1,1)$ in channels $(T,M,H)$, with leading coefficients $(1,p,p)$.
* For any gap $B_j$ use the raw block $W_a(B_j)=S(J_1(U_a,U_1),B_j)$. The first formula for $R_S$ gives a first parameter at index $n_W$. Its orders are $(t_j,0,1)$ and its middle count is $\beta(a+2)$. The modified block $E_{a,b}=Q(J_1(W_a,U_b))$ has orders $(t_j,1,1)$ and a second parameter at $n_E-1$. Each modification preserves the endpoint leading coefficients $1,p_j$.
* For a full step use $S(Y,B)$ where $B$ has hare order two and $M(B)>0$. Its hare order becomes $v_H(Y)+1$ with leading coefficient $\lambda_H(Y)\lambda_H(B)$. This follows from the fresh pair transform with no truncation. Its tortoise order is the sum of the two orders and leading coefficients multiply. If $v_M(Y)=1$ or $0$ then (1) gives $M(S)=\beta(M(Y)+[z]C_2(Y))>0$. Padding $B$ to $J_1(B,U_a)$ before this step records a parameter at the new $n_B+1$ in (2). When $Y=U_b$ the last term records another at $n_S$.

Here and below recording an exponent means that changing the associated length first changes the series at the smaller of the two exponents, provided all earlier choices are fixed and all later corrections start strictly higher. Section 4 ensures these conditions.

## 3. Spending the unused budget

For $s=0$ take all $c$ modified blocks and the $q$ passive blocks. These give $2c$ parameters. Combine them by single joins. The orders are $(t_*,t_*+2,t_*+2)$.

Suppose $s>0$. Begin with the following core of hare order two and positive middle count.

* If $c=1$, take $S(J_1(Z_p,U_1),B_1)$ using one passive prime block. There is such a block since $q\ge2+t_*$. The middle count is positive by (1). This core uses no variables.
* If $c\ge2$, take $S(J_1(W_a(B_1),U_b),B_2)$. This records two variables at $n_W$ and the core length. Its middle count is positive by (1).

Each remaining gap supplies a modified block. There are $s+t_*$ remaining blocks including the unused passive blocks. Perform $s-1$ full steps. At each step pad the core by a single join with $U_a$ using a new variable, use this padded core as $B$, and take $Y=J_1(D,U_1)$ with the next remaining block $D$. This consumes $D$, keeps hare order two and positive middle count, and records one new length. The root of $Y$ is fresh above both alphabets.

For the last full step pad the core once more, use $Y=U_b$ with a new variable and obtain $X=S(Y,B)$ with hare order one and positive middle count. Replace $X$ by $Q(J_1(X,U_d))$ with a third variable. This records three new lengths and brings the middle order to one. Attach the $t_*+1$ unused blocks to this modified core by single joins. The orders are now $(t_*,t_*+2,t_*+2)$, and the endpoint leading coefficients are $1,h$. The number of variables is
$$
 2(c-1)+(s-1)+3=2c+s .
$$
This includes the $c=1$ case. Each full step contributes the factor from the fresh pair formula in the hare channel regardless of the padded length.

In both cases append $t_*$ fresh single maxima. All orders decrease by one at each step. This gives $(0,2,2)$. Use the padding, two tight permutations and final triple of [the classification](middle-classification.md#3-completion-and-counting). Only the singleton count varies before padding, as the odd tight words introduce neither doubles nor triples. The number of double and private triple labels is fixed. In particular the parity correction and number of $Q$ applications are fixed at a given $K$. For large $K$ this produces 3-uniform words with counts $(1,0,h)$.

The complete endpoint polynomials are fixed up to powers of $u$ before completion. Indeed at full steps the hare pair receives a word of order two, so no subtraction occurs. The same holds for all fresh single lifts, while $Q$ at positive hare order multiplies by $u^2$. Fixed total length fixes those powers by monicity. In the middle channel the lifts, padding, forced split and final triple multiply the normalized polynomial by fixed units at $r=0$. For the triple the prefix order is three, so there is no truncation at capacity two. Thus the first differing index is preserved.

## 4. Uniformity in the window size

Order the variables by forming the separate modified blocks first (raw length, then padding length in each), then the initial core, successive full steps and final modification. Every recorded exponent is at least its variable length and at most the sum of the lengths up to that point plus a constant depending only on the chosen witnesses. The variables enter these lengths with coefficient one. No term from a later choice alters an earlier exponent.

For $m=2c+s$ and large $i$, take the $j$th variable in the odd integers of $[4^{j-1}D,2\cdot4^{j-1}D]$, where $D=\lfloor i/(100\cdot4^m)\rfloor$. For $D$ larger than a fixed constant these bands separate every successive recorded exponent even after adding all earlier lengths. Their sum of upper endpoints is below $i/100$, leaving enough room both for all recorded exponents to be at most $i$ and for the completion since $i<3K$. There are $\gg_h(i+1)^m$ choices.

Compare two distinct tuples. At their first differing variable the earlier data coincide. The correction at the smaller exponent is nonzero, by $\beta>0$ or the asserted positive middle count. The other tuple has no such term yet. Subsequent products by common units preserve this first difference and all later corrections are invisible at that index. In a product of two varying series, if only one factor has changed through that index, multiplication by the other factor with constant one also preserves the difference. This proves injectivity on the requested window. For bounded $i$ one fixed completed word suffices after decreasing the lower constant. This proves the proposed lower estimate. $\square$

The [direct checks](profile_windows.py) compare the predicted first differing index with the actual index for every pair in small test boxes. See the [transcript](profile_windows.txt). They also check 3-uniformity, zero middle count and equality of the two full endpoint records.

## Scope and follow-up

The [finite score](../formalizations/modular-cuts/WordWindow.lean) gives $\kappa(6)=2$, $\kappa(9)=4$, $\kappa(12)=3$. [WordWindowPowers](../formalizations/modular-cuts/WordWindowPowers.lean) proves $\kappa(3^r)=3r-2$ for $r\ge2$ and $\kappa(2\cdot3^r)=3r-1$ for $r\ge1$. Lean checks these optimizations. Their interpretation as window exponents is the proposed theorem above.

The [twelve example](middle-twelve.md) recovers all 64 triples at both tested alphabet sizes [by reversed index 30](twelve_attack.txt). A [single coefficient](middle-one-coefficient.md) may suffice away from the low-degree edge. At that edge the [six family](middle-edge-six.md) instead leads to the multiplication table problem.
