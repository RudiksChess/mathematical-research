# Infinitely many prime diagonals

For every integer $j\ge0$, a word with exactly two occurrences of every
letter attains
$$
 (H,T)=(283+130j,283+130j)
$$
under hare and tortoise. A target of length $38+16j$ suffices. In particular
283 is prime (test the primes through 16), and [Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf) gives
infinitely many prime values since $\gcd(283,130)=1$.

## Two cut identities

Let $F$ denote either count, with $F(\epsilon)=1$, and put
$D_F(W)=\sum_{XY=W}F(X)F(Y)$, including empty factors.
The inverse recurrence for $Wm$, where $m$ is a maximum, sums the same
products over cuts of $W$, excluding $m$ from the left factor for hare
and from the right factor for tortoise. This follows by cutting an input
at its first maximum for hare and its last maximum for tortoise. Both
maps require the last output letter to be maximal. Hare also requires
all maxima to be consecutive at the end, by induction on the right factor.

Suppose $A,B$ are nonempty, $m$ is fresh above them, and every interval
of $AB$ crossing the boundary has $F=0$. Then
$$
 F(ABm)=F(A)F(B),\qquad
 D_F(ABm)=D_F(A)F(B)+F(A)D_F(B).                 \tag{1}
$$
Indeed only the cut $A|B$ can contribute to the first identity. For
the second, the cut after $m$ contributes $F(A)F(B)$. The other cuts
give the sum over all three-factor weak cuts of $AB$ by applying the
inverse recurrence to the last factor ending in $m$. Every contributing
triple must cut at the boundary at least once. Cutting there first or
second yields the two displayed terms with $A|\epsilon|B$ counted twice.
Subtracting that duplicate cancels the cut after $m$.

For $A,B$ strictly below $v$, the tortoise identities are
$$
 T(AvBv)=T(Av)T(B),\qquad
 D_T(AvBv)=D_T(Av)T(B)+T(Av)D_T(B).             \tag{2}
$$
The only contributing root cut is immediately after the first $v$.
For the second identity cuts before that occurrence give
$(D_T(Av)-T(Av))T(B)$ by the first identity on each suffix. The cut right
after it gives $T(Av)T(Bv)=T(Av)D_T(B)$. Cuts strictly inside or at the
end of nonempty $B$ have a left factor ending below its maximum. The
last cut restores $T(Av)T(B)$.

## Two seeds and a common maximum

For a word $W$ of length at least two with unique terminal maximum $v$,
write $W^-$ for the word with its last letter removed. Set
$R(W)=vWm$ for a fresh maximum $m$. No hare-positive interval of $vW$
can straddle $v|W$, because such an interval either ends below $v$ or
has separated maxima. By (1) the hare count is preserved, and the hare
binary sum increases by $2H(W)$. By (2), $T(R(W)^-)=T(W^-)$ and
$D_T(R(W)^-)=D_T(W^-)+2T(W^-)$.

Take $P=R^{5+5j}(3321245)$ and $Q=4312345$. Put $s=|P|=17+10j$.
The seed evaluations are finite applications of the inverse recurrence.
For explicit checks these are the products at successive binary cuts,
including both endpoints.

| Word and map | Products | Sum |
|---|---|---:|
| $3321245$, hare | $2,2,9,0,0,0,0,2$ | 15 |
| $332124$, tortoise | $1,1,4,0,0,0,1$ | 7 |
| $4312345$, hare | $5,24,0,0,0,0,0,5$ | 34 |
| $4312345$, tortoise | $13,34,0,0,0,0,2,13$ | 62 |

Consequently
$$
 H(P)=2,\quad D_H(P)=2s+1,\quad T(P^-)=1,\quad D_T(P^-)=s,
 \qquad (H(Q),D_H(Q),T(Q),D_T(Q))=(5,34,13,62).
$$
Relabel $P,Q$ separately by increasing maps so their terminal maxima
coincide and all other letters are disjoint. Write $V=QPm$ with a fresh
maximum $m$. As in the wrapper, any interval crossing $Q|P$ ends below
its maximum or has separated maxima. Thus (1) for hare and (2) for
tortoise give
$$
 H(V)=10,\quad D_H(V)=34\cdot2+5(2s+1)=10s+73,
 \qquad T(V)=D_T(QP)=62+13s.
$$

## Adjustment and completion

For any positive length $k$, make a tight word from a sorted list
of $k$ distinct labels when $k$ is odd, or a sorted list with just its
least label doubled when $k$ is even. Use the list itself for lengths
one and two. Otherwise, for the largest two labels $a<b$, recursively
form $W$ from the remaining list and return $aWb$. For either map
the count is one and the binary sum is $k+1$, by (1) at $a|W$ and
the direct base cases.

Use a tight word $L$ of length $3+3j$ entirely below $V$ and a fresh
maximum $n$. Set $U=VLn$. The boundary $V|L$ cannot be crossed by
a positive interval for either map, since $V$ ends above $L$. By (1),
$$
 D_H(U)=10s+73+10(4+3j)=283+130j=T(V)=T(U).
$$

Form a tight word $C$ from the sorted letters occurring only once in
$U$, adding a new doubled minimum if their number is even. For new
maxima $x<y$ above all these letters, use
$$
 Z=xUxCyy .
$$
The word is double-occurrence. For hare the two terminal maxima
give three weak factors of $xUxC$ by two applications of the inverse
recurrence. No positive interval crosses $x|Ux$ or $Ux|C$, by separation
of maxima or ending below $x$. Thus $H(Z)=H(x)H(Ux)H(C)=D_H(U)$.
For tortoise the terminal pair gives two weak factors of $xUxC$, which
must cut at $xUx|C$. Hence $T(Z)=T(xUx)T(C)=T(U)$ by (2).

For the shorter construction, in the original labels of $P$ let $a$ be
its maximum. Replace that maximum by $a+2$ and take
$Q=(a+1,a,1,4,a,a+1,a+2)$. This identifies the two nonterminal
singletons of $Q$ with the two nonterminal singletons of $P$. Neither
(1) nor (2) used disjointness, and all multiplicities are at most two.
Here $|U|=29+13j$. The only singletons in $U$ are the fresh tops $m,n$
and the singletons of $L$, so $|C|=5+3j$ counting the possible extra pair.
This gives $|Z|=38+16j$. Disjoint nonterminal letters give four more
positions in $C$.

The accompanying script checks both versions for $0\le j\le6$ and
enumerates and forward-simulates every inverse for each map and both
versions at $j=0,1$.
