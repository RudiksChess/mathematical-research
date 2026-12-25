# Powers of two and the first nontrivial gap cost

Corollary of [the finite test](middle-classification.md), with the terminology of [the small endpoint note](middle-small.md). Research draft for Rudik Rompich, developed by OpenAI Codex.

**Claim.** For $h=2^s$, $s\ge2$, the test evaluates to
$$
 c(2^s)=\left\lfloor\frac{s-2}{4}\right\rfloor.
$$
In particular $64$ is the first power of two admitting an infinite middle spectrum at $T=1$. For $s\ge6$ the sharp exponent is $2\lfloor(s-2)/4\rfloor-1$.

**Proof.** Consider a qualifying gap $B$ with $p=H(Bxx)$ a power of two, $x$ a fresh maximum and $t=v_T(B)$. The cost is $\Omega(p)+t-1$. It suffices to exclude $p=4,8$ and $(p,t)=(16,0)$, since then each cost is at least four.

First, for all words with $\lambda_H\le2$ one has $v_M\ge v_H$. This follows by induction on the decomposition in §2 of the small endpoint note. A forced split adds the orders with an extra one. A fresh full decrease cannot lower the middle order more than the hare order, and a short decrease leaves hare order zero. At a separated terminal run of length one the boundary is forced in both channels. At a separated run of length two with gap $A$, the case $v_H(A)<2$ would contribute a factor at least three to $\lambda_H$. Otherwise $\lambda_H(A)\le2$ and induction gives $v_M(A)\ge2$, so crossing is impossible and the boundary is forced. In each of these recursive steps the child hare leading coefficients divide the parent coefficient whenever the induction is used.

Write $b_i=[z^i]C_3(B)$. Then $p=3b_0+3b_1+b_2$. If $b_0=0$, necessarily $b_1=\lambda_H(B)\ge3$ by $M(B)>0$ and the preceding paragraph. If $b_0>0$, a singleton gives $p=3$. Otherwise $b_1\ge1$. This rules out four. For eight we would need $b_0=b_1=1$, $b_2=2$, impossible since the small proper-cut bound forces length two at $b_1=1$.

Suppose $p=16$, $t=0$. Thus $T(B)=1$. Consider first $b_0=0$, so $3\le b_1\le5$.

* At $b_1=3$, equality $e(B)=0$ holds. The equality recursion gives $C_3(B)=zG u^n$ for some $n\ge0$, with $G=3+3z+z^2$, $u=1+z$. Indeed whenever $e=0$ and $\lambda_H=1,3$ the normalized hare polynomial is a power of $u$ times $1,G$ respectively. Constants and forced products preserve this form. A full fresh single lift multiplies the normalized polynomial by $u^2$. A separated single terminal maximum with positive hare order in the gap also applies that multiplier there. A prime gap of cost factor three is an equal pair followed by one maximum or a singleton followed by two maxima, both producing $G$. Thus $3\mid b_2$, ruling out sixteen.
* At $b_1=4$, one has $e(B)=1$. The power-of-two observation of §3 of the small endpoint note gives $C_2(B)=C_3(B)$, contrary to $M(B)>0$.
* At $b_1=5$, we would need $b_2=1$. Take a positive two-piece split. If the word has length at least five then any two-piece split refines with total weight at least two by the small proper-cut bound. Length at most three cannot have two-piece weight five, since there are at most two cuts and a positive pair has weight at most two. At length four a split of sizes $1,3$ or $3,1$ already refines with weight at least two, and a split of sizes $2,2$ can be refined in either part. Thus $b_2=1$ is impossible.

For $b_0=1$, equality $e(B)=0$ gives $C_3(B)=u^{|B|-1}$ by the same normalized-polynomial argument. Hence $p=\binom{|B|+2}{2}$, which cannot be sixteen.

Finally let $b_0\ge2$. Write $B=A y^a$ with $A$ nonempty below $y$. Then $T(B)=1$ forces $v_T(A)=1$. If $v_H(A)=a$, the fresh-run transform has a summand $[u^{a+1}C_3(A)/z^a]_{\ge0}$. Thus $b_1\ge(a+1)b_0$, giving $p\ge18$.

If $v_H(A)<a$ and $a=1$, then $A$ is hare-positive but tortoise-zero, so $|A|\ge3$. Then $[z]C_3(A)\ge2$ and the fresh single lift gives $b_1\ge H(A)+2[z]C_3(A)\ge5$, again impossible. If $v_H(A)<a$ and $a\ge2$, then $b_0\ge a+1$ and $b_1\ge2$. The only possibility under $p=16$ is $a=2,b_0=3,b_1=2$. At hare order zero, $H(Ayy)=3$ forces $A$ a singleton, contradicting $v_T(A)=1$. At hare order one, $H(Ayy)=3$ forces $[z]C_3(A)=1,[z^2]C_3(A)=0$. The two positive pieces cannot refine, so $A$ is a descending pair. Then $B$ is order-isomorphic to $2133$, whose hare linear coefficient is four. This exhausts the cases.

Conversely $B=32144$ has $C_1(B)=zu^3$ and $C_2(B)=C_3(B)=1+3z+4z^2+3z^3+z^4$ by the terminal-run transform on $321$. It gives $(p,t)=(16,1)$ of cost four. Repeating this gap $\lfloor(s-2)/4\rfloor$ times respects both divisibility and budget. The claimed formula follows. $\square$
