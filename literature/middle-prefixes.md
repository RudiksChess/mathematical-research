# Counting middle records from the high-degree end

Research draft for Rudik Rompich, developed with OpenAI Codex. This is a candidate proof pending independent review. We use the [fixed endpoint classification](middle-classification.md) and the [binomial envelope](middle-envelope.md).

Fix composite $h>1$. For every nonempty admissible list $\mathcal L$ let $d$ be its length and $\nu=\sum_{(p,t)\in\mathcal L}(\Omega(p)+t-1)$ its cost, counting repetitions. Put
$$
 \kappa(h)=\max\bigl(\{0\}\cup\{2d+\Omega(h)-2-\nu:\mathcal L\text{ nonempty admissible}\}\bigr).
$$
Thus $\kappa(h)=0$ when $c(h)=0$. Otherwise $2c(h)\le\kappa(h)\le2c(h)+\Omega(h)-2$.

**Proposition.** For each $N>h/2$, put $L=3N$. Among all 3-uniform words $V$ on $N$ labels with $T(V)=1$ and $H(V)=h$, the number of possible vectors
$$
 \bigl([z^{L-1-j}]C_2(V;z)\bigr)_{0\le j\le i}
$$
is $O_h((i+1)^{\kappa(h)})$, uniformly for $0\le i<L$. In particular, the number is bounded independently of $N$ for every fixed $i$. At $c(h)=0$ even the number of **entire** middle records is bounded independently of $N$. No equality of the endpoint cut polynomials is needed. For $i<L-3$ the same bound holds across different $N$ if the reversed polynomial is divided by $(1+t)^{L-1}$ before taking its coefficients.

## 1. A normalized recursion

Work in formal power series modulo $t^{i+1}$. Let $w=1+t$ and abbreviate $C=C_2$, $v=v_H$, $m=v_M$, $\lambda=\lambda_H$. For the nonempty auxiliary words $X$ of the classification with $\lambda(X)\mid h$ and $\lambda_T(X)=1$ put
$$
 k_X=|X|-1-v(X),\quad \widehat C_X=t^{|X|-1}C(X;1/t),\qquad R_X=w^{-k_X}\widehat C_X .
$$
Constants give $R_X=1$. At a forced cut the normalized series multiply.

For a fresh largest $x$ above nonempty $U$ of length $n$, let $b_j=\min(2,j)$ and $D_0=1$, $D_s=w^{s-1}$ for $s>0$. The fresh-run formula of the envelope reverses to
$$
 \widehat C_{Ux^a}=\sum_{j=1}^a D_{a-j} t^{j-1}
     [w^{1+b_j}\widehat C_U]_{\le n}.                              \tag{1}
$$
The bracket retains degrees at most $n$. Indeed before reversal the Laurent product has degree $n$, and its negative powers are discarded before multiplying by the remaining-run factor.

Suppose $v(U)\ge a$. Then $k_{Ux^a}=k_U+2a$. If $m(U)\ge b_a$, every bracket is redundant and (1) on normalized series is multiplication by a fixed series depending only on $a$. For $a=1$ this multiplier is one. Otherwise supply the **length** $n$ and the order $v(U)$ to perform (1) and renormalize. If $n\ge i$, the brackets have no effect through degree $i$, so use a single overflow symbol in place of these data. Orders at all sites requiring lengths will be bounded in terms of $h$ below. If $v(U)<a$ the entire word $Ux^a$ has bounded length by the short-gap estimate, so its series comes from a fixed finite set.

For separated maxima write $X=YBx^a$ as in the classification. The separated contribution is $R_Y R_{Bx^a}$ because $k_X=k_Y+k_{Bx^a}$. When $v(B)\ge a$, use (1) on $B$, whether or not $\lambda_T(Bx^a)=1$. For $v(B)<a$ the suffix comes from a fixed finite set.

Only $a=2,\ M(B)>0$ has an extra crossing. Here the three-slot polynomial $Z(Y)$ satisfies
$$
 \widehat Z_Y=w\widehat C_Y-M(Y)t^{|Y|},\qquad
 \widehat Z_Y=t^{|Y|-1}Z(Y;1/t).
$$
Indeed for $Y=Ux$, (1) at $a=1$ and the three-slot formula replace $w^2$ by $w^3$ under the same truncation. The identity also holds at $Y=x$. The crossing therefore adds
$$
 t^{|B|+2}M(B) w^{-k_{Bxx}}
 \bigl(wR_Y-M(Y)t^{|Y|}w^{-k_Y}\bigr).                           \tag{2}
$$
A long-gap call already supplies $|B|,v(B)$ because $m(B)=0$ in (1). A short gap is known in full. In (2) also supply $|Y|,v(Y)$ if $m(Y)=0$. For lengths exceeding $i$ the corresponding correction is invisible. At lengths $\le i$, the normalized input and the supplied data recover $M$ by taking the coefficient of degree length minus one in $\widehat C$. For a length exactly $i$ use the numerical value when (2) requires it. At every site, the presence of a correction is a binary choice in the description. It need not be inferred from the truncated coefficients.

## 2. How many lengths can occur?

Let $d_X,\nu_X$ be the size and cost of the retained list in the classification. Put
$$
 P_X=(v(X)-m(X))_+,\qquad e_X=\Omega(\lambda(X))+v_T(X)-v(X).
$$
Let $s_X$ count length data in the recursion above, counting overflow symbols as well, using each length only once per node. Explicitly, a full fresh step uses one when $m(U)<b_a$. A full separated step uses one when $m(B)<a$ and one more when $a=2,\ m(B)=m(Y)=0$. A short separated step uses only the latter. We claim
$$
 s_X+P_X\le 2d_X+e_X-\nu_X .                                   \tag{3}
$$
In particular all supplied orders are bounded. Indeed $P_X\le 2d_X$ by the order bound in the envelope, and each supplied order has $m\le1$. The product of retained factors divides $h$, giving $d_X\le\Omega(h)$.

Constants and short fresh runs have $s_X=P_X=0$. At a forced cut the right side adds, as does $s$, while $P$ is subadditive. At a full fresh step $m(X)=(m(U)-b_a)_+$ and $v(X)=v(U)-a$. Thus $P$ does not increase and falls by at least one if the length is used. The right side increases by $a-1$.

At a full separated step set $\eta=\mathbf1_{m(B)<a}$ and $\epsilon=\mathbf1_{a=2,\ m(B)=m(Y)=0}$. The right side adds with an extra $a-1$. The split term gives positive difference of orders at most $P_Y+P_B-\eta$ by the fresh calculation. Here and below, the positive difference for a summand means the positive part of $v(X)$ minus the order of that summand. If there is a crossing, its middle order is $(m(Y)-1)_+$ by the formula for $Z$. Since $v(X)=v(Y)+v(B)-1$ and $m(B)=0$, its positive difference is at most $P_Y+P_B-\epsilon$. For $a=1$ there is no crossing. For $a=2$ and a crossing we have $\eta=1$ and $\epsilon\le1$, so the larger of the two bounds plus $\eta+\epsilon$ is at most $P_Y+P_B+1$. With no crossing the split bound suffices. This proves (3) in the full case.

At a short separated step $v(X)=v(Y)+1$. The split gives positive difference at most $P_Y$. In the absence of a crossing no length is used and the right side cannot decrease. A crossing adds a new retained pair whose cost is precisely the increase in $e$, so the right side increases by two. The crossing gives positive difference at most $P_Y+2-\epsilon$, and only $\epsilon$ new lengths are used. This proves (3).

If $d_X=0$, in fact $s_X=0$. Every inherited child has empty list and $P=0$, so a full lift with $v\ge a$ never has $m<b_a$. No short crossing is possible either.

## 3. Finite descriptions

The length bound alone would not control the number of descriptions if arbitrary strings of operations were needed. Put $g_X=\Omega(\lambda(X))+e_X$. Every fresh short step, separated short step, and full step with $a\ge2$ increases $g$ over the sum for the inherited children by at least one. The remaining steps preserve that sum. Thus there are at most $g_X$ such increasing nodes in the recursion tree. Outside these nodes, a single lift or a single separated step requiring a length is counted by $s_X$. All remaining operations are identities or ordinary products. Delete identities and suppress multiplication by one. A product tree joining the remaining subexpressions uses at most as many additional binary nodes as there are remaining nontrivial nodes, by contracting each stretch of pure products. Thus when $g_X,s_X$ are bounded, there are boundedly many tree shapes, with only finitely many labels depending on $h$ except for the $s_X$ integers, each with $O(i+1)$ choices.

Finally write $V=Axxx$ with $v(A)=3$, $v_T(A)=1$ and $\lambda(A)=h$. Then $g_A=2\Omega(h)-2$ and $e_A=\Omega(h)-2$. Equation (3) and the empty-list observation give $s_A\le\kappa(h)$. Hence there are at most $O_h((i+1)^{\kappa(h)})$ normalized prefixes for $A$. The last application of (1) is determined by $N$ and the prefix for $A$. For $i<L-3$ even the truncations in this last step are irrelevant, so after division by $w^{L-1}$ the output depends only on the normalized prefix for $A$ via a single fixed multiplier. This proves the proposition. $\square$
