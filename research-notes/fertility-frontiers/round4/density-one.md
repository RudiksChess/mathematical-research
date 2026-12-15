# Almost every prime occurs on the diagonal

Among primes $p\le X$, the proportion admitting a double-occurrence word
with $H=T=p$ tends to one as $X\to\infty$. The same conclusion holds
among odd positive integers. This strengthens the progression argument
and uses only the [prime number theorem for fixed arithmetic progressions](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf#page=1).

## Varying the hare count independently

Fix a prime $h\equiv1\pmod4$. Start at $12$ and apply
$(h-5)/4$ **strict** wrappers $W\mapsto aWb$, where $a<b$ are both
fresh above $W$. Append a fresh maximum to obtain $Q_0$ of odd length
$d_0=(h+1)/2$. All letters of $Q_0$ are distinct, so both stack maps
coincide, including on all contiguous intervals. In particular both
weak-cut series agree.

For either map, a strict wrapper multiplies the weak-cut series by
$z^2$, where $z=(1-t)^{-1}$ as in density.md. Indeed every positive
cut decomposition of $aW$ must separate the initial $a$, so its
series is $tzG_W$ after allowing arbitrary initial empty slots.
Appending $b$ applies the rule $G\mapsto z(G-G(0))/t$.
Since $G_{12}=z^2+z^3$, the series just before appending the last
fresh maximum is $z^{d_0-1}+z^{d_0}$. Thus
$$
 H(Q_0)=T(Q_0)=2d_0-1=h,\qquad
 D_H(Q_0)=D_T(Q_0)=(d_0+1)^2-2=(h^2+6h+1)/4 .
$$
Now apply $(d-d_0)/2$ **shared** wrappers $R$ of progression.md for
any odd $d\ge d_0$, producing $Q$ of length $d$. The hare count stays
$h$, and
$$
 D_H(Q)=D_H(Q_0)+h(d-d_0).
$$
The tortoise series of $Q^-$ gains a factor $z^2$ at each step by
the separated-maximum calculation in density.md. Consequently
$$
 T(Q)=2d-1,\qquad D_T(Q)=(d+1)^2-2 .
$$

## Two divisibility conditions

Take $P=R^{(s-7)/2}(3321245)$ for any odd $s\ge7$ and form $V$
as in progression.md, sharing only the terminal maximum of $Q,P$
before appending a fresh maximum. Then
$$
 H(V)=2h,\quad D_H(V)=2D_H(Q)+h(2s+1),\qquad
 T(V)=(d+1)^2-2+(2d-1)s .
$$
The hare binary sum is odd and satisfies $2D_H(V)\equiv1\pmod h$.

Fix a second prime $\ell\equiv1\pmod4$ with $\ell>2h$ and take
$d=(\ell+1)/2$. We claim that every sufficiently large odd integer
$N$ satisfying
$$
 h\mid 2N-1,\qquad \ell\mid 4N-1
$$
is attained, with the threshold allowed to depend on $h,\ell$.
Indeed
$$
 s=\frac{N-((d+1)^2-2)}{\ell}
$$
is integral by $4((d+1)^2-2)-1=(2d-1)(2d+5)$. It is odd since
$d$ is odd, and eventually $s\ge7$. Thus $T(V)=N$. The integer
$$
 c=\frac{N-D_H(V)}{2h}
$$
is well defined by parity and the first divisibility condition.
It eventually exceeds one, since the numerator grows with slope
$\ell-2h>0$ in $s$. A tight lower block of length $c-1$ and a fresh
maximum therefore adjust $D_H$ to $N$ without changing $T$. The
completion of progression.md now supplies a double-occurrence target.
All steps preserve the multiplicity bound two before completion.

## Density

For any $\varepsilon>0$ take a finite set $A$ of primes congruent to
one modulo four such that
$$
 \prod_{h\in A}\left(1-\frac1{h-1}\right)<\varepsilon .
$$
Take a second finite set $B$ in the same class, all greater than
$2\max A$, satisfying the same bound. Existence follows from divergence
of the reciprocal sum over that prime class by the prime number theorem
in arithmetic progressions and partial summation.

Above the maximum of the finitely many thresholds for $A\times B$,
an unattained prime must avoid the class $2^{-1}$ modulo **every**
$h\in A$ or avoid $4^{-1}$ modulo **every** $\ell\in B$.
By the Chinese remainder theorem and the prime number theorem for
the fixed product moduli, the two exceptional sets have upper relative
density at most the respective displayed products. Their union has
upper relative density at most $2\varepsilon$. Letting $\varepsilon$
decrease proves the assertion. For odd integers the same argument uses
denominators $h$ and $\ell$ instead of $h-1$ and $\ell-1$, and the
finite sets can be chosen with those products arbitrarily small too.

This is a density statement. It does not establish that every
sufficiently large prime occurs.
