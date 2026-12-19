# A transition for finite rows when the multiplicity grows

Internal proof draft. Uses §§2–7 of [the simultaneous construction](simultaneous.md) but **no zero hypothesis or prime distribution theorem in growing moduli**. The only sieve input is the classical one-dimensional lower bound. Developed with OpenAI Codex and its agents.

## The claim

Write $\Omega(n)$ for the number of prime factors with multiplicity. Let $J_k(n), M_k(n)$ be as in the companion note, allowing composite first counts and using the extended supremum until finiteness is proved. Put $t=\log X$, $L=\log t$. Let $A_k(n)$ denote either $\log(1+M_k(n))$ or $\log(1+|J_k(n)|)$.

Fix $\alpha>0$, take $k=\lfloor\alpha t/L\rfloor$ and any fixed integer $B\ge\lfloor4/(1-\alpha)\rfloor$ if $\alpha<1$, or any fixed $B\ge1$ if $\alpha\ge1$. Then
$$
 \lim_{X\to\infty}\ \frac{L}{t^2}
 \max_{\substack{X<n<2X\\\Omega(n)\le B}} A_k(n)
 =\frac{(1-\alpha)_+^2}{4}. \tag{1}
$$
For $0<\alpha<1$ the more precise value of the maximum **before normalization** is
$$
 \frac{(1-\alpha)^2t^2}{4L}
 +\frac{(1-\alpha^2)(1-\log((1+\alpha)/2))t^2}{4L^2}
 +O_\alpha(t^2/L^3). \tag{2}
$$
The two lower bounds hold on the same $\gg_\alpha X^{(1-\alpha)/2}/\log X$ integers in that interval. The upper estimates hold also on primes, with no claim here that the lower estimate is attained on primes. For $0<\alpha<1$ we may take $B=\lfloor4/(1-\alpha)\rfloor$. For arbitrary larger fixed $B$ thresholds can depend on $B$. All rows under consideration are finite for large $X$.

The combinatorial content is the cost of losing one unit of balance for each additional copy at the top. Counting only the total number of nodes instead would give a bound independent of $\alpha$.

## 1. The spare root

Assume $H(W)=n$, $T(W)>0$ and $k>B+1$. In the hare tree of [§6](simultaneous.md), stop at the first spare on each path or a unit, whichever comes first. The product of the stopped spare counts is $n$ if the root is full, so at most $B$ such stops occur. The full root then contributes $1-k$ to balance and every other full increment is nonpositive. Units have nonpositive balance. Each spare stop $E$ contains at least $\delta(E)-1$ tortoise lifts. The intervals are disjoint. Thus
$$
 \sum_E\delta(E)-B\le\delta(W)\le\sum_E\delta(E)+1-k,
$$
a contradiction. Hence $V=W$ is spare and $|W|\le kn$ by §7.

## 2. Charging the top multiplicity

Use the proof of §7 with $p$ replaced by $n$, $s_0=\lfloor L^4\rfloor$ and $Z=4k(s_0+1)(2X)^{1/(s_0+1)}$. Thus $\log Z=O(t/L^4)$, there are $b=O(L^8)$ large spares, and at each one $d_E\le s_0$. The charge and length estimates there give $\log |E|\le U/i+O(t/L^4)$ for large spares with $d_E\ge i$, $i=1,2$. Here $m=m_1+m_2$, $P_0$ and $U=\log n-\log P_0$ retain their meanings. A small root gives $\log T(W)=O(t^2/L^4)$ for this witness, so consider a large root.

The root contributes $1-k+\Delta(V)$ to balance. Thus the total number of large lifts is at most $m-k+O(L^8)$. The valuation argument now allows at most $D=B+b s_0=O_B(L^{12})$ copies of each chosen prime, since $v_q(F_W)\le\nu_q(n)$. Taking $y=t/L^{16}$ in the deficit bound of §7 gives
$$
 \log P_0\ge m(L-16\log L)-O_B(t/L^4),\qquad m=O(t/L).
$$
Writing $x=mL/t$, this implies $x\le1+O_B(\log L/L)$ and $x\ge\alpha-o(1)$ if a large root exists. Multiplying the large-lift bound by $U+O(t/L^4)$ gives the leading upper bound in (1) by maximizing $(x-\alpha)(1-x)$. For $\alpha\ge1$ this is interpreted using the positive parts of both factors. For $\alpha>1$ there is eventually no large root. For $\alpha<1$, if $\Delta(V)\ge2$, all large lifts cost at most $U/2+O(t/L^4)$, giving at most half the leading constant. Thus only $\Delta(V)=1$ matters for (2).

In that case $V$ contributes $2-k$. All first large spares with inclusive shift at least two lie strictly below it. Subtracting the root loss in **both** lift counts of §7 bounds the large lifts outside these earlier stops by $m_1-k+O(L^8)$, as well as all large lifts by $m-k+O(L^8)$. Consequently
$$
 \log T(W)\le(j-k)U+O_B(t^2/L^4),\qquad j=\lceil m_1+m_2/2\rceil .
$$
The first group may now have repeated primes, but deleting at most $B$ choices removes all repetitions, since their excess per prime is bounded by $\nu_q(n)$ and $\sum_q\nu_q(n)\le B$. As in §7, the second group costs at least $(m_2/2)\log(C_1t)-O_B(L^{12}\sqrt t)$. Therefore $\log P_0\ge S(j)-O_B(t/L^4)$, accounting also for rounding and the $O_B(L)$ loss for the first group. When $j<k$ the displayed upper bound already suffices. Otherwise we may bound the right side by
$$
 \max_{j\ge k}(j-k)(\log n-S(j))+O_B(t^2/L^4).
$$
For any fixed $0<\alpha<1$ the maximum is positive of order $t^2/L$, by testing $j=\lfloor (1+\alpha)t/(2L)\rfloor$. The maximizing index is interior, $j\asymp_\alpha t/L$, and adjacent comparisons give
$$
 (j-k)\log q_j\le \log n-S(j)+\log q_j,\qquad
 \log n-S(j)\le(j+1-k)\log q_{j+1}.
$$
As $\log q_j=L+O_\alpha(1)$, $S(j)=jL+O_\alpha(j)$, the quantity $v=S(j)$ equals $\lambda t+O_\alpha(t/L)$ with $\lambda=(1+\alpha)/2$. The prime number theorem with remainder now gives
$$
 j=v/L+(1-\log\lambda)v/L^2+O_\alpha(t/L^3).
$$
Substitution yields (2) because $(v-\alpha t)(t-v)=(1-\alpha)^2t^2/4-(v-\lambda t)^2$. These bounds apply to every positive entry, hence to the row maximum and to the cardinality by $|J_k(n)|\le1+M_k(n)$.

## 3. Matching family

Let $0<\alpha<1$. Use the label choice of [§4](simultaneous.md), now with $M=k$ and budget $4t k\prod_{a\in I}a\le X^\lambda$. Retain the choice of $s$ modulo 84. Since the largest ordinary prime is asymptotic to $\lambda t$, it exceeds $k$; the class $C$ is again reduced modulo $Q=kP$. Moreover
$$
 v=\log P=\lambda t+O_\alpha(L),\qquad
 r=|I|=v/L+(1-\log\lambda)v/L^2+O_\alpha(t/L^3).
$$
Here $r-k\sim(1-\alpha)t/(2L)>0$, and $\pi(2k+11)=o(t/L)$, ensuring the required ordinary gaps. Choose free factors with $Y=X/(1000Pkr)$ as before, which tends to infinity faster than any power of $t$. For **every integer** $n\in(X,2X)$ congruent to $C$ modulo $Q$, the lemma applies. The log number of distinct entries and log size of each are at least $(r-k+2)(t-v)-O_\alpha(t)$, giving exactly the expansion in (2) by the preceding algebra.

To get bounded $\Omega$, write $H_0=X/Q\ge X^{1-\lambda}$ and sieve the progression at level $D_0=H_0/(\log X)^4$. Choose fixed $2<\sigma< (B+1)(1-\lambda)$ and $z_0=D_0^{1/\sigma}$. For each prime below $z_0$ not dividing $Q$, the progression indices avoid one class. Add an arbitrary forbidden class even at primes dividing $Q$ (the progression values there are already units). By CRT the surviving indices are exactly a translate of an interval of consecutive integers sieved by all primes below $z_0$. For each squarefree $d$ on these primes the excluded intersection has count $H_0/d+O(1)$, uniformly in the translate. The [one-dimensional lower linear sieve](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf) (Theorem 14.8 with density $1/q$ at primes $q$, Mertens' product estimate and positive lower function at $\sigma>2$) gives
$$
 \gg_\sigma H_0/\log z_0-O(D_0)\gg_\alpha X^{1-\lambda}/\log X
$$
survivors, choosing $\sigma$ in terms of $\alpha$ using the stated minimal $B$. These have no prime factor below $z_0$, so $\Omega(n)\le\log(2X)/\log z_0\le\sigma/(1-\lambda)+o(1)<B+1$, hence at most $B$ by integrality. This proves the lower assertion. For $\alpha\ge1$ nonnegativity and the existence of primes suffice for (1).

**Scope.** This is a theorem about extrema over a restricted range of row indices. The sieve produces integers with bounded factor count. Replacing them by primes in the matching family at $\lambda>1/2$ would require a new argument. Neither the upper nor the lower result determines the typical prime behavior.
