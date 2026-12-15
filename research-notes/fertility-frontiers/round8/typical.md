# A growing exponent for almost every prime row

**Proposed theorem.** For every fixed $B>0$ some $c_B>0$ gives, for all sufficiently large $X$ and all but $O_B(X/(\log X)^B)$ integers $1\le n\le X$,
$$
 \log|\mathcal B_n|\ \ge\ c_B\frac{(\log X)^{3/2}}{\sqrt{\log\log X}} .
$$
Here $\mathcal B_n$ is the finite set of middle-word values defined in [the construction](construction.md). Hence both the cardinality and maximum of $\mathcal J_p$ satisfy the same logarithmic lower bound (with a smaller constant) for almost every prime, with any prescribed logarithmic saving in the exceptional proportion. This strengthens the [fixed-power result](../round5/heights.md). It leaves a gap to the scale $(\log p)^2/\log\log p$.

The idea is to give each factor a large prime that records its identity, then add one further prime to separate different products in the second moment.

## 1. A family with large reciprocal mass

Write $t=\log X$, $K=B+12$, $z=t^K$, $L=\sqrt{t\log t}$ and
$r=\lfloor c\sqrt{t/\log t}\rfloor$ for a sufficiently small fixed $c=c(B)>0$. Form labels $a=hu$, where
$$
 e^{2L}<h\le e^{3L}\text{ is prime},\quad
 1\le u\le e^L,\qquad p\mid u\Longrightarrow p>z .
$$
This representation is unique. Give each label weight $1/a$. The total weight $W$ satisfies $W\gg_B L/\log t$ by Mertens' estimates. Here are the details of the rough-integer input.

The harmonic weight of the primes $h$ tends to $\log(3/2)$. For $e^{L/2}\le y\le e^L$, include and exclude primes through $z$ up to the first odd order at least $(\log t)^2$. The normalized main term differs from $\prod_{p\le z}(1-1/p)$ by at most $\sum_{j> (\log t)^2}(\sum_{p\le z}1/p)^j/j!=o(1/\log z)$. Rounding costs at most $(1+z)^{O((\log t)^2)}=e^{o(L)}$ integers. Bonferroni gives at least $\gg y/\log z$ eligible integers through $y$. Partial summation gives harmonic mass $\gg L/\log z$ through $e^L$. For completeness, the prime number theorem and partial summation give the limit for the $h$ range, $\sum_{p\le z}1/p=O(\log\log z)$ and $\sum_{p\le z}(\log p)/p=O(\log z)$. For $s=1+1/\log z$ we have
$$
 \prod_{p\le z}\frac{1-p^{-s}}{1-p^{-1}}
 \le \exp\left((s-1)\sum_{p\le z}\frac{\log p}{p-1}\right)=O(1).
$$
The Euler product at $s$ is bounded by $\zeta(s)\le1+\log z$, giving the required lower bound $\gg1/\log z$ for the product of $1-1/p$.

Make $r$ independent draws proportional to the weights. For any prime $p>z$, the probability that $p$ divides a label is $\ll_B(\log t)/p$. Indeed the harmonic weight of multiples in the $u$ range is at most $(1+L)/p$ before normalization, and the prime $h$ contributes $O(1/p)$. Consequently the probability that any two of $2r$ independent labels have a common divisor greater than one is
$$
 O_B\left(r^2(\log t)^2\sum_{j>z}j^{-2}\right)=O_B(t^{-B-9}).
$$
Retain only pairwise coprime tuples of $r$ labels and forget order. For each tuple $I$ use $A_I,D_I$ as in (1) of the construction. With $c$ small enough, $W\ge 4r$, $4c<1/40$, and
$$
 S=\sum_I 1/A_I=(1-o(1))W^r/r!\ge 2^r,\qquad A_I\le e^{4rL}\le X^{1/40}.
$$
Two independent tuples chosen proportional to $1/A_I$ still have probability $O_B(t^{-B-9})$ of sharing a prime, by conditioning on internal coprimality.

## 2. Separating the congruences

Let $Z=X^{1/10}$, and let $b$ run over primes in $(Z,2Z]$. For each $(I,b)$ require
$$
 n\equiv bD_I+A_I d(b)\pmod{A_I b}. \tag{3}
$$
For fixed $b$ these events are disjoint. Indeed $4n\equiv A_I\bmod b$ recovers the actual integer $A_I<b$. Its prime factors above $e^{2L}$ are exactly the $h$'s. For each such $h$, writing $a=hu$ for the corresponding label gives
$$
 4nu\equiv b(A_I/h)\pmod h.
$$
This determines $u$ uniquely because $h\nmid n$, $u<h$, and the labels are pairwise coprime. Thus even two different partitions of the same product cannot collide.

## 3. Second moment over the integers

Let $N(n)$ count events (3) and sample $n$ uniformly through $\lfloor X\rfloor$. Put $V=\sum_b 1/b\asymp 1/t$ by the prime number theorem, and $\mu=SV$. The number of events is at most $2 X^{1/40}ZS$ since $\#\{I\}\le X^{1/40}S$. Thus all single and pair counting errors from rounding are $O(X^{-1}(2X^{1/40}ZS)^2)$ in total for the second moment and $O(X^{-1}2X^{1/40}ZS)$ for the first. Relative to $\mu^2$ and $\mu$ respectively they are $O(X^{-1/2})$.

The first moment is therefore $\mu(1+O(X^{-1/2}))$. The diagonal contributes this amount to the second moment. Distinct events with the same $b$ cannot meet. For $b\ne b'$ let $g=(A_I,A_J)$. If $g=1$ the contribution before rounding is exactly $1/(A_IA_Jbb')$. If $g>1$, CRT gives zero unless
$$
 bD_I\equiv b'D_J\pmod g,
$$
and otherwise the contribution is $g/(A_IA_Jbb')$. Both $D$'s are units modulo $g$. For each fixed $b$, counting **all integers** in the prescribed class gives
$$
 \sum_{b'\text{ compatible}}1/b'\le(Z/g+1)/Z\le2/g,
$$
since $g<Z$. The exceptional pairs therefore contribute at most
$O_B(V S^2 t^{-B-9})=O_B(\mu^2 t^{-B-8})$. Thus
$$
 \Pr(N=0)\le \operatorname{Var}(N)/(\mathbb E N)^2
 \ll_B \mu^{-1}+t^{-B-8}+X^{-1/2}\ll_B t^{-B}.
$$

## 4. Reading the rows

Discard $n<X^{9/10}$ as well. For a successful event the full product is $A=A_I b\le 2 X^{1/8}$, the largest label is at most $2X^{1/10}$ and $D/A=O((r+1)X^{1/10})$. Thus $n\ge2D+4A$ and $Y=n/(8A(r+1))>X^{7/10}$ for large $X$. The counting bound (2) with $r+1$ labels gives $\log|\mathcal B_n|\gg rt$. For an exceptional proportion $O((\log X)^{-C})$ among primes simply use $B=C+2$ and the prime number theorem. No uniform distribution theorem for primes in growing progressions enters this proof.
