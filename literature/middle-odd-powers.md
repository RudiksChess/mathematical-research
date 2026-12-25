# Odd prime powers and an existence criterion for odd endpoints

Corollary to [the finite test](middle-classification.md). Research draft for Rudik Rompich developed by OpenAI Codex. A retained pair means exactly a pair in that test.

**Proposition.** Every odd integer $h$ with $\Omega(h)\ge3$ has infinite middle spectrum at $T=1$. For any prime $p\ge5$ put $\tau_p=\min\{t:(p,t)\text{ retained}\}$, setting it to infinity for an empty set. This minimum can be computed once for $p$, independently of the exponent. For every $s\ge2$,
$$
 c(p^s)=
 \begin{cases}
 s&\tau_p=0,\\[2pt]
 \min\left(s-2,\left\lfloor(\tau_p s-2)/(2\tau_p-1)\right\rfloor\right)
      &1\le\tau_p<\infty,\\[2pt]
 \min(s-2,\lfloor s/2\rfloor)&\tau_p=\infty .
 \end{cases}
$$
The last case applies to $p=5,7$. The first applies to every prime $p\equiv1\pmod6$ with $p\ge37$. At $p=3$ one directly has $c(3^s)=s$ for $s\ge2$.

**One progression of gaps.** Let $R=21122$. This is $x B x x$ with $B=11$. Thus $T(R)=M(R)=1$, and the forced hare cut $2|1122$ gives
$$
 C_3(R)=z C_3(1122)=6z+7z^2+O(z^3).
$$
Indeed $1122$ has six hare preimages by three slots. Its three proper two-piece cuts contribute weights $3,1,3$. Consequently $H(Ryy)=25$ for a fresh maximum $y$, so $(25,0)$ is retained. For any $a\ge1$ consider $J_1(R,U_a)$ where the tight word $U_a$ has length $a$ and at most one doubled label. The first two counts stay one, while the hare polynomial is multiplied by $(1+z)^{a+1}$. The new first coordinate of the retained pair is $25+6(a+1)$. This proves retention of $(m,0)$ for $m=25$ or $m\ge37$ congruent to one modulo six.

If $3\mid h$, the singleton gap gives $(3,0)$ of cost zero. Otherwise among any three prime factors of an odd $h$, counted with repetitions, two agree modulo six. Their product is composite, at least $25$ and congruent to one modulo six. The only missing number in that progression is $31$, a prime. Thus that product gives a retained pair of cost one, permitted by $\Omega(h)\ge3$. The finite test proves the first assertion.

**Optimizing prime powers.** Every prime $p\ge5$ has $(p^2,0)$ retained by the progression. A retained pair $(p^a,t)$ with $a\ge2$ can always be replaced by $(p^2,0)$, using no more divisibility or cost. If $\tau_p=0$ choose $s$ copies of $(p,0)$, attaining the trivial upper bound. If $\tau_p=\infty$ use only squares. Otherwise $k$ single factors and $l$ squares have constraints
$$
 k+2l\le s,\qquad \tau_p k+l\le s-2.
$$
For a fixed total $m=k+l$, take the least allowed $k=\max(0,2m-s)$ since $\tau_p\ge1$. The constraints then become $m\le s-2$ and $(2\tau_p-1)m\le\tau_p s-2$, as claimed.

**Why five and seven are different.** If $\lambda_H(B)\le2$, then $v_M(B)\ge v_H(B)$ by induction on the decomposition of §2 of the small endpoint note. At a fresh terminal run the middle order drops by at most the hare decrease when the latter is full, and hare order zero is automatic otherwise. At a separated terminal run of length one the boundary is forced in both channels. At a separated terminal run of length two the gap must have hare order at least two, since otherwise the hare leading coefficient gains a factor at least three. Its own hare leading coefficient is at most two, so induction gives zero middle count on the gap and prevents a crossing piece. In these recursive uses the child leading coefficients divide the parent. Constants and forced concatenations are immediate.

Therefore a retained gap $B$ of hare order one has $\lambda_H(B)\ge3$, giving $H(Bxx)\ge9$. For hare order zero a singleton gives three. A positive pair gives six or nine by the three-slot rule. A longer positive word has proper cuts of total weight at least two by §2 of the small endpoint note, so $H(Bxx)\ge9$. This excludes five and seven and finishes the proof. $\square$
