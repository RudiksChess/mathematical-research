# A discrete proof of the projection step

**Rudik Rompich · draft for review**

This is an alternative to the smoothing and differentiation in the [all-pairs projection](lower-new.md#7-using-every-pair-of-coordinates). It uses only one digit of conditional information to detect a collision. A longer block of digits measures the unknown slope. The argument below proves the proposed projection estimate (8) under the hypotheses of Section 1 there for fixed $k\ge3$ and $v k(k+1)/4>u$. It uses the same residue sampling and stopping argument, so the two proofs share dependencies.

## 1. Precision grids

Take the sampling of [Section 1](lower-new.md#1-the-projection-claim). Use $d=\log_2\ell$, $T=uL/d$, $W=(v+o(1))L/d$ and the poles $A,B$. Conditional on the poles and any $w=1,\ldots,W$, the transformed vector $Z$ is uniform on a fixed set of at most $\ell^T$ integer vectors. The set can depend on the poles. It is independent of $w$ and all coordinate sizes are at most $\ell^{O_k(T)}$. Choose one integer $n\asymp_k T$ with $\ell^n$ more than twice the absolute value of every coordinate. In this section entropies and information are in base $\ell$.

For a sample $z$ and integer vector $q$ let $R_z(q)$ be the negative log probability of its coordinate residues to $\max(0,q_i)$ digits under that uniform law. Thus $R_z$ is nondecreasing and in $[0,T]$. Write $\Delta_i$ for a unit forward difference and $H(q)=\mathbb E_z R_z(q)$. Then $0\le\Delta_i H\le1$ and
$$
 \Delta_i\Delta_j H\le0,\qquad
 \mathbb E_z(\Delta_i\Delta_j R_z)_+\le 1/\ln\ell\qquad(i\ne j). \tag{1}
$$
Indeed, given the coarse cell, the mixed difference is the log of the product of the two additional digit probabilities divided by their joint probability. Its mean is nonpositive by Jensen, since the expected ratio is at most one. The positive-part bound follows from $\ln^+ x\le x$. Constant extra digits cause no difficulty.

Set $\mathbf a=(0,1,\ldots,k)$ and $q(b,w)=b\mathbf1+w\mathbf a$. For **any** fixed translation $l\in\mathbb Z^{k+1}$ and $i\ne j$ we have
$$
 \sum_{w=1}^W\sum_{b\in\mathbb Z} -\Delta_i\Delta_jH(q(b,w)+l)=O_k(T). \tag{2}
$$
Here is a telescoping proof. Write $M_i(w,l)=\sum_b\Delta_i H(q(b,w)+l)$, between 0 and $n$ since only $0\le b+iw+l_i<n$ can contribute. In $M_i(w+1,l)$ reindex $b$ by subtracting $i$. The difference from $M_i(w,l)$ moves each coordinate $j<i$ down by $i-j$ digits and each $j>i$ up by $j-i$, keeping coordinate $i$ fixed. Expand in unit steps, in a fixed order. The decreases contribute nonnegative summands $-\Delta_i\Delta_j H$ at fixed translates and the increases contribute their negatives. Sum over $w$ and argue by descending induction on $i$. For $i=k$ there are no negative terms, so each translated sum is at most $n$. For smaller $i$ all the negative terms have total absolute size $O_k(T)$ by the already proved estimates for larger indices and symmetry. This bounds each positive sum by $O_k(T)$. The translation of any specified step can be chosen freely by varying $l$, since the unit step order is fixed. This proves (2).

Average over uniform independent $b\in\{0,\ldots,n-1\}$ and $w\in\{1,\ldots,W\}$ and over $Z$ given the poles. Equations (1) and (2) give, uniformly in $l$,
$$
 \mathbb E|\Delta_i\Delta_j R_Z(q+l)|=O_k(1/T+1/\ln\ell)=:O_k(\eta). \tag{3}
$$
The use of the unconditional law given the poles at this step is essential.

## 2. From a pair test to a step along the grid

Put $D=\lfloor\sqrt{\ln\ell}\rfloor$, so $D\to\infty$, $D\eta\to0$, and $D\le U$ in the residue sampling. Let
$$
 a_i(q)=D^{-1}\sum_{s=0}^{D-1}\Delta_i R_Z(q+s\mathbf1),\qquad
 P(q)=D^{-1}\sum_{s=0}^{D-1}R_Z(q+s\mathbf1).
$$
For each $i<j$,
$$
 D^{-1}(R_Z(q+D(e_i+e_j))-R_Z(q))=a_i(q)+a_j(q)+o_{L^1}(1), \tag{4}
$$
where $e_i$ is a coordinate vector. Expand along coordinate $i$ then $j$. In the $s$th increment of either coordinate, keep that coordinate unchanged and move all others to their positions at $q+s\mathbf1$. Each increment changes in mean absolute value by at most $O_k(D\eta)$ by (3). Likewise
$$
 P(q+\mathbf a)-P(q)=\sum_i i\,a_i(q)+o_{L^1}(1). \tag{5}
$$
Indeed expand each step $\mathbf a$ in unit increments. For the $h$th increment of coordinate $i$ ($0\le h<i$), move the other coordinates to the common translation $s+h$, at cost $O_k(\eta)$ in mean per increment. Replacing the average over $s+h$ by that over $s$ costs at most $2h/D$ in mean, since $\mathbb E\Delta_i R_Z$ is in $[0,1]$ at every point. Implicit constants can also depend on the fixed parameters $u,v$. All errors here average over the original experiment. No conditional monotonicity of the sample information increments is needed.

## 3. One ambiguous digit

If the conditional Shannon entropy $H(X\mid S,Y_S)$ in bits is at least a fixed positive multiple of $L$ along a sequence, the information $I_1$ of [Section 2](lower-new.md#2-entropy-integral-with-a-split-at-the-middle-coordinate) has mean bounded below by the chain rule. It has bounded second moment since $\Pr(I_1>1+t)\le\ell^{-t}$ for $t\ge0$. Thus $E=\{I_1\ge\epsilon\}$ has probability at least some $\beta>0$ for sufficiently small fixed $\epsilon>0$. As in [Section 5](lower-new.md#5-a-stronger-argument-using-all-prefixes-of-a-random-residue), $E$ depends only on $X,S,b$. Multiplication by the unit $(A-S)^k$ preserves the conditional digit partitions on a single line.

For fixed $i<j$ the probability that $E$ holds and the left side of (4) is below $1-\epsilon$ is $o(1)$. Draw two independent samples given $b,A,B,w,S,Y_S$ and the first $b$ digits of $Z_0$. If the bad event has probability $p$, both samples satisfy it with probability at least $p^2$. When the first satisfies $E$, agreement on the next digit costs at most $\ell^{-\epsilon}$. Otherwise their difference in $Z_0$ has valuation exactly $b$, and their coarse cells at $q$ agree. The first vector and the shift retain their original joint marginal under this resampling. Fix the first vector $X$, $b,A,B,w$ before choosing $S$. There are at most $\ell^{(1-\epsilon)D}$ possible offending refined cells inside this coarse cell, by their conditional masses under the uniform vector law. Each determines the ratio of the two displacements, after dividing by the corresponding powers $\ell^{b+iw},\ell^{b+jw}$. This ratio is $t^{j-i}\bmod\ell^D$ for the unit $t$ of Section 1 there. It admits at most $k$ roots since $\ell>k$, each lifting uniquely by the binomial expansion. The conditional cost per cell is at most $2k\ell^{-D}$. Thus $p^2\le\ell^{-\epsilon}+2k\ell^{-\epsilon D}$.

Combining (4) and (5) with Markov's inequality, outside probability $o(1)$ on $E$ every pair sum is at least $1-2\epsilon$ and the error in (5) is at most $\epsilon$. The [all-pairs inequality](lower-new.md#7-using-every-pair-of-coordinates) applied to the nonnegative $a_i$ gives
$$
 P(q+\mathbf a)-P(q)\ge (1-2\epsilon)k(k+1)/4-\epsilon.
$$
The failure of this last inequality is determined by $X,A,B,b,w$ alone. Apply the [first bad prefix argument](lower-new.md#5-a-stronger-argument-using-all-prefixes-of-a-random-residue), with this one-digit event $E$. On a set of $(X,A,B,b)$ of probability at least $\beta/2$ each shell gives conditional probability at least $\beta/2-1/\ell$ of $E$. Consequently some fixed $(X,A,B,b)$ satisfies the inequality for all but $o(W)$ integer steps. All other steps have nonnegative increment. Summing telescopes to at most $T$ because $0\le P\le T$. This contradicts $T/W\to u/v<k(k+1)/4$ for small enough $\epsilon$.

The new argument proves the projection claim in the draft without a derivative estimate. The numerical application still uses the starting records, word operations and prime distribution assumptions detailed in [the lower-bound note](lower-new.md).
