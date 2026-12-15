# Prime diagonals of positive relative density

The progression proof extends to **almost every prime congruent to 3
modulo 10**. In particular the lower relative density among all primes
is at least $1/4$. The same construction covers a set of relative natural
density one in the integers congruent to 3 modulo 10.

Use the notation and identities of progression.md. Choose
$d\equiv7\pmod{10}$, $d\ge7$, and put $Q=R^{(d-3)/2}(123)$. Then
$$
 H(Q)=5,\quad D_H(Q)=5d-1,\quad T(Q)=2d-1,\quad
 D_T(Q)=(d+1)^2-2.
$$
Here is a verification of the two tortoise formulas. Let $C_k(W)$
be the sum of products of tortoise counts over cuts into $k+1$
possibly empty words, and set $G_W=\sum_{k\ge0} C_k(W)t^k$,
$z=(1-t)^{-1}$. The inverse recurrence gives, for fresh $m$,
$$
 G_{Wm}=z(G_W-T(W))/t .
$$
Indeed, ignoring trailing empty slots, the final nonempty slot
ending in $m$ contributes a binary cut after deleting $m$.
For $v$ above $B$, one has $G_{vBv}=z^2G_B$. To see this, if the
two $v$'s are together the whole nonempty slot has weight $T(B)$
by (2), giving $z^2T(B)$ after arbitrary empty slots on both sides.
If they are separate the first nonempty slot must be $v$ alone,
giving $tzG_{Bv}=z^2(G_B-T(B))$. Thus each application of $R$
multiplies the series of the word with last letter removed by $z^2$.
Initially $G_{12}=z^2+z^3$ by the fresh-maximum formula applied to
$G_1=z^2$. Consequently $G_{Q^-}=z^{d-1}+z^d$. Its first-degree
coefficient is $2d-1$ and its second-degree coefficient is $d^2$.
Applying the fresh-maximum formula once more gives the stated counts.
The two hare formulas follow from (1) and the direct seed values.

For any $s\equiv7\pmod{10}$, $s\ge7$, take
$P=R^{(s-7)/2}(3321245)$. The same shared-maximum construction yields
$$
 H(V)=10,\quad D_H(V)=10(d+s)+3,\quad
 T(V)=N=(d+1)^2-2+(2d-1)s .
$$
Notice that $N\equiv3\pmod{10}$ and
$$
 4N-1=(2d-1)(2d+5+4s).
$$
When $c=(N-10(d+s)-3)/10\ge2$, use a tight adjustment of length $c-1$
and complete as before. This gives the diagonal $N$. For fixed $d$ the
inequality holds for all sufficiently large $s$, since $2d-1>10$.

Now fix a prime $\ell\equiv13\pmod{20}$. Then $d=(\ell+1)/2$ is
admissible. For every sufficiently large $N\equiv3\pmod{10}$ with
$\ell\mid4N-1$, the identity above gives an integer
$s=(N-((d+1)^2-2))/\ell$, since
$4((d+1)^2-2)-1=(2d-1)(2d+5)$ and $\ell$ is odd. Reduction modulo
10 gives $s\equiv7\pmod{10}$. Hence the construction applies.

Take any finite set $E$ of primes $\ell\equiv13\pmod{20}$. Except for
finitely many exceptions, unattained primes congruent to 3 modulo 10
must avoid the single nonzero class $4^{-1}$ modulo each $\ell\in E$.
By the Chinese remainder theorem and the prime number theorem in
arithmetic progressions for the **fixed** modulus
$10\prod_{\ell\in E}\ell$, their upper relative density in this
prime class is at most
$$
 \prod_{\ell\in E}\left(1-\frac{1}{\ell-1}\right).
$$
The sum of reciprocals of primes in the class 13 modulo 20 diverges,
by the same prime number theorem and partial summation. Enlarging $E$
therefore makes the bound arbitrarily small. No uniform estimate
in a growing modulus is used. For all integers in the class 3 modulo
10 the identical CRT argument replaces $\ell-1$ by $\ell$.
