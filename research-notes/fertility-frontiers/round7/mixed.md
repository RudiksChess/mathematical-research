# Three letters suffice for the finite–cofinite transition

Consider a totally ordered alphabet. Choose a sign H or T at every letter.
For a nonempty input word split at its first maximum if the sign of the
maximum is H, and its last maximum if the sign is T. Apply the same rule
recursively to the two subwords, concatenate their outputs and append
the selected maximum. The empty input maps to itself. A sign assignment
thus defines one deterministic transformation. At each letter two
transformations have an ordered pair of signs.

Let $F,G$ denote the respective preimage counts. Call a letter **active**
if its pair is HT. Unless stated otherwise the allowed pairs are HH, HT
and TT. Write $\Omega(n)$ for the number of prime factors counted with
multiplicity, and $\operatorname{Cat}_j=\binom{2j}j/(j+1)$.

**Theorem.** Suppose the largest letter of a target $W$ is active and
occurs exactly $k\ge2$ times. If $F(W)=n>0$, then
$$
 G(W)\le\operatorname{Cat}_{2n-2}
$$
under either of the following conditions.

1. $\Omega(n)<k$. All other multiplicities are unrestricted.
2. Below the maximum, the sum over active letters of the numbers of
   occurrences after their first occurrence is less than $k$.

Conversely, fix $k\ge2$ and $n>0$ with $\Omega(n)\ge k$.
If three active letters $u<v<m$ are available with arbitrarily many
distinct letters below $u$, every sufficiently large integer $t$ is
realized by a $k$-uniform target with $(F,G)=(n,t)$ using precisely
$u,v,m$ as its three highest letters. The signs on all lower labels
may be prescribed arbitrarily. In particular, one may fix the same
three active letters for all $t$ on the alphabet
$\mathbb N+\{u<v<m\}$, taking every other pair HH or TT.

Thus for $k$-uniform targets with active largest letter, a pair of
ordered transformations differing on only two used letters never has
an unbounded positive row. Three differences suffice. The alphabet
condition for the construction is a sufficient one. On $\mathbb N$
itself a fixed triple has only finitely many lower letters, so this
specific construction there requires triples with unbounded room below.
In fact, on $\mathbb N$ for a *fixed* ordered pair of assignments,
consider only targets with an active largest letter. If infinitely
many letters are active, choose three of them sufficiently high for
each construction. The original threshold follows for this restricted
class. If only finitely many letters are active, the largest letter
is bounded, so for fixed $k$ there are only finitely many uniform
targets in this class. These statements allow the used alphabet
to omit letters.

## 1. Cut data and a length inequality

Use $S$ for either count. The inverse recurrence sums
$S(A)S(B)$ over all cuts $AB=X$ for target $Xm$ ending at a maximum.
It forbids $m$ in $A$ for sign H at $m$, and in $B$ for sign T.
Indeed a preimage is uniquely recovered from the two child inputs by
inserting $m$ between them. Set $S(\varnothing)=1$. A word ending
below its maximum has count zero. The recurrence also bounds $S(X)$
by $\operatorname{Cat}_{|X|}$ by induction, since there are at most
all binary cuts.

Let $C_j^S(X)$ be the sum of the products of the counts over the weak
cuts into $j+1$ consecutive pieces, empty pieces allowed. Write $D_S=C_1^S$,
$P_X=\sum_{j\ge0}C_j^S(X)t^j$, $z=(1-t)^{-1}$, and denote the order
and first positive coefficient of $P_X$ by $v_S(X)$ and $\lambda_S(X)$.
Splitting into singletons guarantees existence. Suppress $S$ when clear.
Put $q(X)=C_{v(X)+1}(X)-\lambda(X)$. For nonempty words we will use
$$
 2q(X)\ge |X|+v(X)+1. \tag{1}
$$

The following recursions prove (1) by induction. Empty and constant
words have $P_X=z^{|X|+1}$ by weak compositions, which suffices.
All $C_j$ are nondecreasing in $j$ by adjoining an empty piece.

* At a forced boundary $A|B$ with nonempty sides, meaning no positive
  interval crosses it, $P_{AB}=(t/z)P_A P_B$. Mark the cut just after
  the last nonempty left piece, suppressing any trailing left empties.
  Hence $v=v_A+v_B+1$, $\lambda=\lambda_A\lambda_B$, and
  $q=q_A\lambda_B+q_B\lambda_A$.

  This proves (1) in the forced case since the two additive constants
  on the right of (1) pay for the new cut and the final constant.
  The boundary after a last maximum followed by a nonempty suffix is
  always forced.

* At a fresh maximum $m$, $P_{Xm}=z(P_X-S(X))/t$. Delete $m$ from
  the last nonempty piece and apply the inverse recurrence to introduce
  a binary cut, ignoring trailing empty pieces until multiplying by $z$.

* If the local sign at $m$ is T, $Y$ ends in a maximum $m$, and
  $B$ is strictly below $m$, then $P_{YBm}=P_Y P_B$, allowing $B$
  empty. A piece containing both indicated maxima must end at the
  second, and the inverse cut inside this piece is forced immediately
  after the first. These terms give $P_Y S(B)$. If separated, the
  piece containing the first ends there, so their contribution is
  $(t/z)P_Y P_{Bm}$. The fresh-maximum formula gives the identity.
  Thus $v=v_Y+v_B$, $\lambda=\lambda_Y\lambda_B$ and
  $q=q_Y\lambda_B+q_B\lambda_Y+\lambda_Y\lambda_B$. This proves
  (1), including for empty $B$, and repeating the terminal maximum
  simply multiplies the series by $z$.

* If $X$ lies strictly below $m$ and the sign at $m$ is H, then
  $S(Xm^a)=C_a(X)$ for $a\ge1$, by splitting the input at the $a$
  maxima. Such outputs have all copies of $m$ terminal. The order
  becomes $(v(X)-a)_+$. Indeed, in a cut with $j$ separators, suppose
  the first piece meeting the run contains $c$ maxima with $s$ pieces
  before it. Removing those maxima yields $s+c+1$ slots for $X$.
  Thus $v(X)\le s+c\le j+a$. When $v(X)\ge a$, equality at the
  minimal $j$ forces $s=j,c=a$. Conversely collapsing the final
  $a+1$ slots of any minimal cut of $X$ gives exactly these contributions.
  The leading coefficient is unchanged. The same collapse for the
  coefficient one step higher gives at least $C_{v(X)+1}(X)$, so
  $q$ does not decrease and (1) persists.
  When $v(X)<a$, cuts before or at the end of $X$, followed by cuts
  strictly inside or after the run, give
  $$
  D_S(Xm^a)= C_{a+1}(X)+\sum_{j=1}^a C_j(X).
  $$
  Subtracting $C_a(X)$ leaves at least $C_{v(X)+1}(X)+a-1-v(X)$.
  Hence $q$ increases by at least $a-v(X)$, enough for (1).
  For sign T the single fresh maximum has exactly the same formulas
  with $a=1$. Subsequent repetitions use the preceding product rule.

These cases exhaust the induction. For sign H, a terminal run
preceded by a nonempty gap after an earlier maximum has a forced
boundary after that earlier maximum, since crossing would end too low
or contain separated maxima. One consequence for nonempty $X$ is
$$
 v_S(X)<a,\quad p=C_a^S(X)
 \quad\Longrightarrow\quad
 p\ge 1+q(X)\ge (|X|+v_S(X)+3)/2. \tag{2}
$$

## 2. Two bounds on the difference of orders

Let $w(X)$ be the sum of $(\#_x(X)-1)_+$ over active letters $x$.
For every $X$,
$$
 e(X)=\Omega(\lambda_F(X))+v_G(X)-v_F(X)\ge0,\qquad
 d(X)=w(X)+v_G(X)-v_F(X)\ge0. \tag{3}
$$
At $d=0$ one has $\lambda_G\le\lambda_F$. At $e=0$ one has
$$
 \lambda_G(X)\le\operatorname{Cat}_{2\lambda_F(X)-2}. \tag{4}
$$
We prove these statements together. In using products for (4), recall
that $\operatorname{Cat}_i\operatorname{Cat}_j\le
\operatorname{Cat}_{i+j}$ by concatenating balanced parenthesis words,
and $(a-1)+(b-1)\le ab-1$ for positive integers $a,b$.

Empty and constant words are immediate. A common forced boundary adds
the two $e$ values and at least adds the two $d$ values, since $w$ is
superadditive on concatenation. The leading coefficients multiply,
so the equality claims follow. This covers words not ending at a
maximum, and separated maxima at HH. At TT with separated maxima
the preceding product rule gives the same argument, including any
repetitions at the end.

For $X=U m^a$ with $U$ nonempty and strictly below $m$, put
$\alpha=a$ if the first sign is H and $1$ otherwise. Define $\beta$
similarly for the second sign. We have $\alpha\ge\beta$. If
$v_F(U)\ge\alpha$, the first leading count is inherited. Each
quantity in (3) increases by at least
$\alpha-\min(\beta,v_G(U))\ge0$. Equality requires equality on $U$
and inheritance of both leading counts. If $v_F(U)<\alpha$ the
first order is zero and the leading count is at least two by (2).
Thus $e>0$ and $d\ge0$. Equality in $d$ requires $w(X)=0$, in
which case the two maps coincide on every subword, because every
letter at which they differ occurs at most once.

It remains to handle an active maximum with separated occurrences.
Write $X=Y B m^b$ where $Y$ ends at $m$, $B$ is nonempty below $m$
and $b\ge1$. Then
$$
 v_F(X)=v_F(Y)+1+(v_F(B)-b)_+,\qquad
 v_G(X)=v_G(Y)+v_G(B),\qquad
 \lambda_G(X)=\lambda_G(Y)\lambda_G(B).
$$
If $v_F(B)\ge b$, the first leading count is also a product and
$e(X)=e(Y)+e(B)+b-1$, proving the assertions for $e$.
Otherwise set $p=C_b^F(B)\ge2$. Then
$$
 \lambda_F(X)=\lambda_F(Y)p,\qquad
 e(X)=e(Y)+\Omega(p)+v_G(B)-1 .
$$
Equality requires $e(Y)=0$, $p$ prime and $v_G(B)=0$. In this case
$\lambda_G(B)=G(B)\le\operatorname{Cat}_{|B|}\le
\operatorname{Cat}_{2p-3}$ by (2), proving (4) by multiplication.

For the second invariant $w(X)\ge w(Y)+w(B)+b$, because the maximum
is active and already occurs in $Y$. Therefore
$$
 d(X)\ge d(Y)+d(B)+b-1+\min(v_F(B),b).
$$
Equality at zero requires $b=1$, $v_F(B)=0$ and both smaller
$d$ values zero. Since $C_1^F(B)\ge F(B)=\lambda_F(B)$, the
first leading count dominates the second as required.

## 3. The finite side

When both counts are positive, write $W=Xm^k$ with all letters of $X$
below the active maximum $m$. The constant case has both counts one.
Otherwise $v_F(X)\le k$ and $v_G(X)\le1$. If $v_F(X)<k$, (2) gives
$|X|+1\le2n-2$ and $G(W)=G(Xm)\le\operatorname{Cat}_{2n-2}$.
If $v_F(X)=k$, then $n=\lambda_F(X)$. Under either hypothesis of the
theorem the corresponding inequality (3) forces $v_G(X)=1$ and
equality in that inequality. Hence $G(W)=\lambda_G(X)$ and the
claimed bound follows from (4) or $\lambda_G(X)\le n$.
Here $n\le\operatorname{Cat}_{2n-2}$ also for $n=1$.

## 4. Construction with three prescribed active levels

Factor $n=a_0\cdots a_{k-1}$ with each $a_i\ge2$ by grouping prime
factors. Call a nonempty word tight if both series are $z^{|W|+1}$.
Every constant word is tight. If $L,R$ are tight, $L$ ends above every
letter of $R$, and $y$ exceeds both, then $[L,R]_y=LRy$ is tight by
the forced boundary and the fresh maximum formula. This works for
all possible signs. A tight word of any positive length can be made
by starting with a singleton or an equal pair, then repeatedly adding
two higher fresh letters by $[x,W]_y$ with $x<y$ above $W$.

Use the three active letters only at the levels $u<v<m$. Let
$P,R,X,B_1,\dots,B_{k-1},C$ be tight, $P$ ending above $R$, with
$P,R,X$ below $u$ and all other blocks below $v$. Let $|X|=a_0-1$
and $|B_i|=a_i-1$. Form
$$
 A=P R u X u,\qquad
 W=A v B_1 v\cdots B_{k-1}v C m^k .
$$
The $k$ forced boundaries after the $v$'s require all $k$ cuts for
$F$. The first block $Av$ has count $a_0$ since the cut of $A$ after
the first $u$ is forced. The other marked blocks have counts $a_i$.
For $G$, the cut before $C$ is forced. Repeated use of the
separated-maximum rule at $v$ leaves $G(Av)=D_G(A)$. The series
of $A$ for $G$ is the product of the series for $PRu$ and $X$.
Consequently
$$
 F(W)=n,\qquad G(W)=|P|+|R|+2+a_0 .
$$

Here are the multiplicity details. For $k=2$ take a singleton $P$,
use disjoint lower labels in the tight recipes above, and choose
$|R|=t-a_0-3\ge1$. Use a tight $C$ on the letters still occurring
once, starting with the smallest if their number is odd and with a
new doubled minimum otherwise. Wrap by consecutive increasing pairs.

For $k\ge3$ use the tight recipes for $X$ and the $B_i$ on disjoint
low labels. Permute factors to put a three first when possible. Choose
high labels as follows.

* Normally take $P=z_0^{k-1}$ immediately below $u$ in the chosen
  ordering. Supply $k-3$ more copies of $u$ by replacing the maxima
  of selected $B_i$ by $u$. Each weight is one or two, the latter
  exactly for a factor three. Use as many twos as possible, then ones.
  If the desired sum is odd and a factor differs from three, the
  ordering ensures at least one weight one. With only twos and even
  desired sum the selection also works. Put $h_1=u,h_2=z_0$.
* If $k$ is even and all factors equal three, choose
  $w_0<z_0<q<u$ above the low labels. Take
  $P=[z_0^{k-1},w_0^k]_q$. Use $(k-2)/2$ blocks equal to $u^2$
  and $(k-2)/2$ equal to $q^2$, leaving one low pair. Put
  $h_1=q,h_2=z_0$.

Both high labels $h_1,h_2$ now need one copy. Fill the low deficits
as a list of $D$ individual letters. All other labels below $h_2$
needed for padding are fresh above the low labels. Begin $R$ with
a fresh run of length $k$, then join successive right constant runs
with new increasing roots. Use $D$ singleton runs for the deficits.
For any length $L\ge k+2D+k(k+1)$ write
$L-k-2D=(k+1)j+r$, $0\le r\le k\le j$. Supply $j$ additional
labels. For $j-r$ of them use a right run of length $k$. For the
others use two right runs of lengths one and $k-1$. Choose the
initial run above all right runs and the increasing roots above
them all, but below $h_2$. Thus $R$ is tight of length $L$.

Write $y_1>\cdots>y_s$ for the roots of $R$ and put
$(r_1,\ldots,r_{s+2})=(h_1,h_2,y_1,\ldots,y_s)$.
Choose three fresh constant runs $E_1,E_2,E_3$ of length $k$ below
all roots, with $E_3$ above $E_2$. Set
$$
 C_{s+2}=[E_3,E_2]_{r_{s+2}},\qquad C_{s+1}=[C_{s+2},E_1]_{r_{s+1}},
 \qquad C_i=[C_{i+1},y_i^{k-2}]_{r_i}\quad(i=s,\ldots,1).
$$
The inequalities $r_i>r_{i+1}>y_i$ ensure every join is tight.
Setting $C=C_1$ supplies the remaining copies and completes the
construction. All intermediate choices require only finitely many
ordered letters below the fixed $u$ for each $t$.

## 5. One reversal suffices to break finiteness

Fix $k\ge2$. Use three high levels $z<y<m$ with pairs HT, TH, HT
respectively. All lower letters have pair TT. Let $a<z$ and take
$k$ nonempty, disjoint, $k$-uniform words $U_i$ on successively
descending alphabets below $a$, each with common count one. Their
lengths can be arbitrarily large. Start with a run of length $k$,
then concatenate two such words in descending alphabet order and
append $k$ copies of a fresh maximum. The common binary cut is forced
and the new maximum is of type TT.

Set
$$
 B=z^{k-1}a^k z U_1\cdots U_k,\qquad X=B y^k,\qquad W=Xm^k .
$$
In the initial block $z^{k-1}a^k z$ the first map has order one
and leading count $k+1$, by the forced boundary and the constant
binary sum. The second has order zero and count one. The remaining
$k$ boundaries of $B$ are forced for both maps. Thus the pairs
$(v,\lambda)$ for $B$ are $(k+1,k+1)$ and $(k,1)$.
At the reversed level $y$ the first order drops by one and the
second by $k$, preserving both leading counts. Therefore
$$
 F(W)=k+1,\qquad G(W)=D_G(X)\ge(|X|+3)/2 .
$$
These targets are $k$-uniform and $\Omega(k+1)<k$ since $k+1<2^k$
for $k\ge2$. Hence permitting even one reversal below the active
maximum invalidates the finite implication. To keep all three upper
letters fixed throughout the family, use an infinite ordered initial
segment below them.

**Exact progression.** For $j\ge0$ take $U_1$ to be a single run
extended $j$ times by joining one more run and a fresh maximum run,
and take the other $U_i$ to be single runs. Each has cut series
$z_*^{|U_i|+1}$ for $G$, writing $z_*=(1-t)^{-1}$ to distinguish
the series variable from the letter $z$. Indeed a forced join followed
by the first fresh maximum multiplies the two series and the remaining
$k-1$ maxima multiply by $z_*^{k-1}$. The first block of $B$ also
has this form by the T rule at $z$. Its $k$ forced joins therefore
give $P_B^G=t^k z_*^{|B|+1}$. In particular $C_k^G(B)=1$ and
$C_{k+1}^G(B)=|B|+1$. The H rule at $y$ gives
$$
 D_G(X)=C_{k+1}^G(B)+\sum_{i=1}^k C_i^G(B)=|B|+2.
$$
This gives all the pairs
$$
 \boxed{(F(W),G(W))=(k+1,\ k^2+2k+2+2kj)},\qquad j\ge0.
$$
For $k=2$ the row at three thus contains $10,14,18,\ldots$.
This is an inclusion. It does not determine the full row.

## Reproduction and scope

Run `python3 mixed.py` with Python 3.9 or later. The script checks
56,211 pairs of a rank-normalized nonempty word of length through five
and an ordered sign assignment. It tests both invariants, both equality
conclusions and the finite bound when applicable. Another 148 tests
construct uniform targets for $2\le k\le6$ and use direct inverse cuts
to check both counts. These include the exceptional even all-three case
and assignments with arbitrary reversals strictly below the top three.
Thirty further targets test the single reversal of §5.

The estimate here is deliberately elementary. It does not extend the
stronger numerical bounds for the constant-sign hare/tortoise pair.
The proof is a mathematical draft. The finite checks do not constitute
a formal verification, and no literature priority is claimed.

As a separate test, [forward.py](forward.py) computes the whole forward
histogram for each assignment of tie choices on all normalized words
through length six. It pops smaller letters, and pops equals exactly
for sign T. Indeed a first maximum remains on the stack until the
final drain for sign H. For sign T each next copy of the maximum
pops the previous one, so the last copy separates the two recursive
calls. The script compares 143,028 individual word and policy cases
against the inverse recursion in [mixed.py](mixed.py), including
zero counts. See [the per-length totals](forward.tsv).
