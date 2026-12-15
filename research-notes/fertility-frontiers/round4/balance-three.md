# Prime tortoise counts at balance two

Let $\delta$ count strict ascents minus strict descents. For a
tortoise-positive word $W$ of length $n$ and balance one, write $t=T(W)$.
Then
$$
 t\le n,\qquad D_T(W)=t(2n+3-t)/2 .
$$
In particular if a word of balance two has prime tortoise count $p$,
then $p\le 2n$.

Here are details. Use the identities (1) and (2) of progression.md.
A tortoise-positive word ends in its maximum. A repeated maximum
gives $W=AvBv$ and the two shorter positive factors $Av,B$ of (2).
Their balances sum to the balance of $W$, assigning zero to the
empty word. If the maximum is unique, write $W=Xv$.
For nonempty $X$ with $T(X)=0$, the positive binary cut of $X$ gives
two nonempty positive factors $A,B$. No positive interval can cross
their boundary, since by the overlap lemma it would merge with both
to make $X$ positive. Thus (1) applies. The boundary descends, since
two positive factors with a nondescending boundary concatenate
positively. For the latter fact, insert a preimage of the first
factor immediately before the first output leaf in the inverse tree
of the second, as its left child. Tortoise permits equality on the
left. Equivalently, induct on the second factor by its inverse cut,
prepending to its first nonempty child and using the singleton case
if there is none. Consequently the two balances add to that of $W$,
the final ascent canceling the descent.

In both factorizations the counts multiply, the ratios $D_T/T$ add,
and the two lengths sum to $n-1$. The base cases are the empty word and a singleton,
each with $T=1$ and $D_T=n+1$. The only other operation is appending
a fresh maximum to a nonempty positive word, raising balance by one.
This proves nonnegativity of balance by induction and also proves
$T=1$ at balance zero. At balance zero the entire weak-cut series is
$G_W=z^{n+1}$, with $z=(1-u)^{-1}$, by the unit series lemma of
[the tortoise note](../TORTOISE.md).

At balance one, in either multiplicative case exactly one factor has
balance one, the other zero. By induction, adding the latter factor's
length plus one to the former ratio yields the claimed formula, and
$t\le n$ persists. In the remaining case $W=Xv$ with $X$ positive of
balance zero, $G_X=z^n$. Thus $t=D_T(X)=n$, and
$D_T(W)=D_T(X)+[u^2]G_X=n+n(n+1)/2$, as required.

Finally let $\delta(W)=2$ and $T(W)=p$ prime. In either multiplicative
case one factor has count $p$. If its balance is one, apply the bound
above. If two, apply induction on length. Balance zero is impossible.
In the remaining case $W=Xv$ with positive $X$ of balance one, put
$r=T(X)\le n-1$. Then
$$
 2p=r(2n+1-r).
$$
The second factor is strictly larger than $r$. Hence $r\le 2$,
since for $r>2$ it would be a divisor of $2p$ at least $p$ and the
other factor would be at most two. This gives $p\le 2n$.

See [the search proof](search.md) for the application to reduced witnesses.
