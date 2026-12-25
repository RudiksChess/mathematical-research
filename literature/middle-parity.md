# A parity bound on the second nonzero hare coefficient

Research draft for Rudik Rompich, developed with OpenAI Codex. This strengthens the threshold estimates of the [binomial envelope](middle-envelope.md). The proof is a candidate pending independent review.

For every nonempty word $X$ with multiplicities at most three, let $v(X)=v_H(X)$, $\lambda(X)=\lambda_H(X)$, and
$$
 b(X)=[z^{v(X)+1}] C_3(X;z),\quad
 j(X)=|X|-1-v_T(X),\quad
 \delta(X)=\mathbf1_{2\mid\lambda(X)} .
$$
The next coefficient is understood to be zero beyond the degree.

**Proposition.** Without any restriction on the tortoise leading coefficient,
$$
 b(X)\ge j(X)-\delta(X).                                       \tag{1}
$$
The parity correction is needed at $212$, with $C_3=z(2+z)$ and $C_1=(1+z)^2$.

## Short fresh runs

Suppose $A=Ux^a$, with $U$ nonempty below $x$, $1\le a\le3$ and $q=v(U)+1\le a$. Then
$$
 [z] C_3(A)\ge |A|-\mathbf1_{|A|=2}.                          \tag{2}
$$
Indeed, writing $n=|U|$, the cuts at or before the end of $U$ contribute at least
$$
 \binom{a+1}{q-1}+\binom{a+1}{q}\left\lceil 2(n-q)/3\right\rceil
$$
by the one-piece refinement argument of the envelope. For $q=2$, also count $Ux|x^{a-1}$ with weight at least one. For $q=1$ count the cuts $Ux^s|x^{a-s}$ for $1\le s<a$, each of weight at least $s+1$ by the fresh slot formula. At $n=q$ these estimates give at least $q+a$ except when $q=a=1$, where the bound is one. The second binomial factor is at least two. Thus increasing $n$ from $q$ adds at least $n-q$ to this lower estimate. In the exceptional case $q=a=1$, for $d=n-q\ge1$ we have $2\lceil2d/3\rceil\ge d+1$. This proves (2).

## Induction for (1)

We will use that $b(X)\ge1$ whenever $\lambda(X)>1$. In a minimal positive split of such a word at least one piece has length at least two, since the all-singleton split has weight one. Refine that piece using the envelope's proper-cut bound.

Constants satisfy (1) with equality. At a forced split into $Y,Z$ we have $j_X=j_Y+j_Z$, $\lambda_X=\lambda_Y\lambda_Z$ and $b_X=b_Y\lambda_Z+b_Z\lambda_Y$, writing subscripts for evaluation. If at most one leading coefficient is even the claim follows by addition. If both are even, $b_X\ge b_Y+b_Z+1$ since $b_Y,b_Z\ge1$. This saves the second parity penalty.

At $X=Ux^a$ with $v_U\ge a$, the leading coefficient persists and $b_X\ge b_U+(a+1)\lambda_U$ by the term using all $a$ maxima together. The quantity $j$ increases by at most $a+1$. The short fresh case follows from (2).

In the separated case $X=YBx^a$, where $Y$ ends at maximum $x$, $B$ is nonempty below $x$ and $a=1,2$, put $Z=Bx^a$. We have the same formulas for $b,\lambda$ as at a forced split, but
$$
 j_X=j_Y+|B|+a-v_T(B).
$$
If $v(B)\ge a$, then $b_Z\ge b_B+(a+1)\lambda_B$ and $\lambda_Z=\lambda_B$. The forced-split calculation with the extra $a+1$ proves the claim. Otherwise $Z$ satisfies (2). For $|Z|\ge3$, use $b_X\ge b_Y+|Z|$ and $\delta_X\ge\delta_Y$. At $|Z|=2$ we have $\lambda_Z=2$, $b_Z=1$, $j_X=j_Y+2$ and $\delta_X=1$. Here $2b_Y+\lambda_Y\ge j_Y+1$ by (1) for $Y$, since $\lambda_Y\ge1+\delta_Y$. This proves (1). $\square$

## Consequences for the finite test

* Suppose $V=Axxx$ is 3-uniform on $N$ letters with $T(V)=1$ and $H(V)=h>1$. Then $v_T(A)=1$ and $\lambda_T(A)=1$ by the fresh formula. Necessarily $N\ge3$, since at $N=1$ the word is constant, and at $N=2$ the nonempty $A$ is constant. If $q=v(A)+1\le3$, put $\ell=\lambda(A)$. By (1), $b(A)\ge3N-6$. For $q=1,2$ we have $h\ge4+4(3N-6)\ge3N+2$. For $q=3$ the prime-factor bound forces $\ell\ge2$, so $h=4\ell+b(A)\ge3N+2$. Hence **$N>(h-2)/3$ suffices** to force $v(A)=3$, $\lambda(A)=h$. The upper bounds using that reduction can start at this threshold.
* For an active gap $B$ with $p=H(Bxx)$ and $t=v_T(B)$, the case $v(B)=0$ gives $p\ge3+2(|B|-1)$ by the proper-cut estimate. If $v(B)=1$, the order bound $v_M(B)\ge v(B)-2d(B)$ of the envelope forces at least one retained factor, because $M(B)>0$. Hence $\lambda(B)\ge3$. Here one may apply the auxiliary-word bound with any fixed multiple of $\lambda(B)$ as ambient endpoint. By (1),
$$
 p=3\lambda(B)+b(B)\ge |B|-1-t+3\lambda(B)-\delta(B)\ge |B|+8-t .
$$
Thus the two cases have respective cutoffs $\lfloor(p-1)/2\rfloor$ and $p+t-8$. In an admissible list $t\le\Omega(h)-2$, so both bounds can be enforced before word generation.

## Independent finite checks

The [forward scan](prefix_attack.py) and [transcript](prefix_attack.txt) check (1), (2), and the length budget of the [prefix proof](middle-prefixes.md) on their respective domains. Among 174,221 words there were 55 failures of the proposed inequality with the parity correction removed, and no failures of (1). The budget was checked at 27,988 words with unit tortoise leading coefficient. These computations test the induction, with no inference from finite data to arbitrary lengths.
