# A one-divisor criterion for the diagonal

**Computer-assisted claim.** Let $M=15437822400$. If $N$ is coprime to
$M$ and $4N-1$ has any divisor $\ell$ satisfying
$$
 10^7\le\ell\le\sqrt N ,
$$
then $N$ occurs on the double-occurrence diagonal. In particular the
criterion applies to primes. There is no second shifted divisor condition.
This leaves the case where $4N-1$ has no divisor in the interval open.

Use the series notation and cut identities of [the unified construction](../round4/unified.md). Write
$z=(1-t)^{-1}$, $G$ for the hare series, and
$L(G)=z(G-G(0))/t$ for a fresh maximum. Write $C=1+t^2z$.

## Two kinds of words

A word of type U has tortoise count one. A word of type P ends in a
unique maximum and deleting this letter leaves a type U word. We use
only multiplicities at most two. The following recipes suffice.
All alphabet choices in a product are disjoint except where matching
terminal maxima is specified.

* The singleton is type U with $G=z^2$. A strict shift of $k=0$ or
  $k\ge2$ positions multiplies both series by $z^k$ using wrappers
  of lengths two and three. For the singleton alone $k=1$ is allowed
  by taking a constant pair.
* J joins two U words on descending alphabets with a fresh maximum.
  Its series is their product and its type is U.
* L takes a U word $X$, makes an allowed strict shift by $k$, then
  appends a fresh maximum. Its type is P and series $L(z^kG_X)$.
* S first strictly shifts a U word by two positions. Match its unique
  terminal maximum with that of a P word, concatenate in this order,
  and append a fresh maximum. The series is $z^2G_U G_P$ because no
  hare-positive interval crosses the boundary. The truncation has
  tortoise count $1\cdot1$ by the separated-maximum rule. Thus this is P.
* Recipe C takes the P output $W$ of recipe L, writes $u=\max W$, and
  forms $v u W m m$ with $u<v<m$. Its series is $z^3 C G_W$.
  Its tortoise count is one because the cut of $v u W$ is forced after
  $v$ and the separated maxima give $T(uW)=T(W^-)=1$. Its type is U.
* Recipe B takes a U word $X$ and $k\ge3$. First strictly shift by
  $k-3$ positions, except at $k=4$ where we do no shift. Denote the
  shifted word by $Y$. Use fresh letters $\max Y<u<v<m<n$ and form
  $v u Y m m n$, doubling the initial $v$ when $k=4$. The hare series
  is $L(Cz^kG_X)$. The two descending boundaries before $Y$ force
  the initial tortoise series to have valuation two with leading
  coefficient one. Appending $m$ decreases that valuation by one,
  repeating it multiplies by $z$, and appending $n$ decreases the
  valuation to zero. Thus the type is U.

For the hare correction used in B and C let $A$ denote the word before
the final $mm$. Its first two cut coefficients vanish since there are
two uncrossable boundaries. In C the second boundary cannot be crossed
because an interval would end below $u$ or have separated maxima.
For $Amm$, cuts putting both maxima together contribute $zG_A/t^2$,
by the three-factor inverse rule on the last nonempty factor. Cuts
putting them apart contribute $tzG_{Am}=z^2G_A$, since the last
nonempty slot is then a singleton. Multiplying their sum by the
two forced-boundary factors $(t/z)^2$ gives $1/z+t^2=C/z$.
The two singleton prefixes have series product $z^4$, or $z^5$ with
the first doubled. This proves both series formulas.

## The finite cover

The script one_divisor.py constructs P words in recipe form, recording
$a=H(P_0)$ and $b=D_H(P_0)\bmod a$. It recomputes the recipe trees
from their leaves, checking their types, lengths below $10^6$, and
full binary sums below $10^9$. No exhaustive generation claim is
needed. The resulting finite guarantee is that every unit $N$ modulo
$M$ has such a P word and an odd $5\le h\le5001$, $h\ne7$, with
$$
 (a,h)=1,\qquad ah\mid M,\qquad ah\le10^6,\qquad
 N\equiv hb\pmod a,\qquad N\equiv ag\pmod h .
$$
Here $g=4^{-1}\bmod h$, with the additional option $g=1$ when $h=9$.

To verify coverage, combine each pair by CRT. Start at modulus one
with residue zero. For each successive coprime factor $f$ from
$64,81,25,49,11,13,17$, extend every surviving residue $x$ modulo $m$
to $x+jm$, $0\le j<f$. Keep only units and remove classes covered by
a recipe whose modulus $ah$ now divides $mf$ but did not divide $m$.
This induction cannot lose a possible exception. The final list is empty.

## Construction after selecting a row

For $g=4^{-1}$ make $Q_0$ as in unified.md from $12$ by a strict shift
of $(h-5)/2$ and a fresh maximum. For $h=9,g=1$ take $Q_0=1223$,
with hare count 9 and binary sum 28 by direct inverse cuts. In both
cases $H(Q_0)=h$, $D_H(Q_0)\equiv g\pmod h$,
$D_H(Q_0)<10^8$ and the tortoise series of $Q_0^-$ is
$z^{d_0-1}+z^{d_0}$ where $d_0=|Q_0|$. The exceptional case follows
by repeating the maximum of $12$.

A shared wrapper can increase the length of any P word, or of $Q_0$,
by any sufficiently large integer. Use the shared join of a tight word
of length one or four with the given word, identifying only their
terminal maxima, followed by a fresh maximum. This adds two or five
positions, multiplying both the full hare series and the truncated
tortoise series by $z^2$ or $z^5$. For the latter assertion use
$G^T_{AvBv}=G^T_{Av}G^T_B$ from [the tortoise series note](../TORTOISE.md). The length-four tight word
can be $2113$. Thus every increment at least four is possible.

Extend $Q_0$ to length $d=(\ell+1)/2$. Set $A(d)=(d+1)^2-2$.
Its new counts are $T(Q)=2d-1=\ell$, $D_T(Q)=A(d)$ as in unified.md.
Since $4A(d)-1=\ell(\ell+6)$,
$s=(N-A(d))/\ell$ is integral. Extend $P_0$ to length $s$.
Indeed $N\ge10^{14}$, $d\le(\sqrt N+1)/2$, $A(d)\le(\sqrt N+3)^2/4\le N/2$ and hence
$s\ge\sqrt N/2$, which leaves ample room. This gives
$T(P^-)=1$, $D_T(P^-)=s$ by the unit-series lemma.

Join $Q,P$ at their terminal maxima with a new maximum appended, obtaining
$V$. Then
$$
 T(V)=A(d)+\ell s=N,\quad H(V)=ah,\quad
 D_H(V)=aD_H(Q)+hD_H(P)\equiv N\pmod{ah}.
$$
Each shared extension by $j$ adds $j$ times the hare count to the binary
sum. Thus
$$
 D_H(V)\le 20000\cdot10^8+5001\cdot10^9+10^6(d+s)
 \le 7.001\cdot10^{12}+0.2N,
$$
using $a\le20000$ from the script, $d\le\sqrt N\le N/10^7$ and
$s\le N/10^7$. In particular $c=(N-D_H(V))/(ah)$ is an integer
at least two. A tight adjustment of length $c-1$ and the completion
of unified.md supply the required double-occurrence word.

## Reproduction

Run `python3 one_divisor.py` for the finite cover and
`python3 one_divisor_check.py` for 90 independent inverse-cut checks
on short recipe trees. The cover uses 282539 residue classes on
1668 moduli. The successive numbers of uncovered units are
32, 1108, 7996, 70128, 14755, 503, 0. The series degree needed at a
child is one more than at its parent for a lift and unchanged for a
product, a shift, or the correction multiplier. The series in recipes
B and C gain one less power of $z$ than the actual number of positions
added at the doubled maximum. The evaluated lengths therefore increase
by $k+2$ for B and $k+5$ for C.
