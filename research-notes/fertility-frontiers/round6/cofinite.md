# A uniform construction for products of k factors

Rudik Rompich · research draft for review · December 2026

**Cofinite side.** Fix $k\ge2$ and integers $a_0,\ldots,a_{k-1}\ge2$.
For every sufficiently large integer $t$, there is a word in which
every letter occurs exactly $k$ times and
$$
 H(W)=\prod_{i=0}^{k-1}a_i,\qquad T(W)=t.
$$
The proof gives an explicit sufficient threshold and a [generator](witness.py).
For $k=2$ this is the earlier [joint construction](https://github.com/RudiksChess/joint-fertility).
The new step is simultaneous completion of two words for $k\ge3$.

## 1. The counting identity

Use the [cut notation and identities (2)–(4)](finite.md). Call $U$
tight if both series are $z^{|U|+1}$. This gives both counts one
and $D_H(U)=D_T(U)=|U|+1$. Every constant word is tight by weak
composition. If $L,R$ are nonempty tight words, the last letter
of $L$ exceeds every letter of $R$ and $y$ exceeds both words, then
$$
 [L,R]_y=L R y
$$
is tight by the forced boundary and fresh maximum identities. This
condition allows the two subwords to share some smaller labels.
For every positive length we may start with one letter or a doubled
letter and add two fresh larger letters at each step by $[x,U]_y$,
$x<y$. Only length two has a doubled maximum in this recipe.

Take nonempty tight words $P,R,X,B_1,\ldots,B_{k-1},C$ with
$|X|=a_0-1$ and $|B_i|=a_i-1$. Choose $P$ ending above $R$,
$u$ above $P,R,X$, and $v,m$ above all other letters, with $u<v<m$.
The letters of $B_i,C$ may include $u$. Set
$$
 A=P R u X u,\qquad
 W=A v B_1 v \cdots B_{k-1} v C m^k.
$$
Then
$$
 H(W)=\prod_i a_i,\qquad T(W)=|P|+|R|+2+a_0. \tag{1}
$$
Indeed, in the hare split before $m^k$ every $v$ forces a cut after
it, since a crossing would end below $v$ or contain separated maxima.
The $k+1$ slots are precisely $Av,B_1v,\ldots,B_{k-1}v,C$.
For tortoise the last $v$ forces the sole cut before $C$ and the
repeated-maximum identity gives $D_T(A)\prod_i T(B_i)T(C)$.
Now $PRu$ is tight. In $D_H(A)$ the split after the first $u$ is
forced, giving $H(PRu)H(Xu)=a_0$. For tortoise $G_A^T=G_{PRu}^T G_X^T$,
giving (1).

For $k=2$, take $P$ a singleton, $|R|=t-a_0-3\ge1$, and build
$R,X,B_1$ by the recipe on disjoint letters, avoiding $P,u$.
Choose $C$ tight on the labels occurring once so far, excluding
$v,m$. For an odd number of such labels start with the least.
For an even number start with a fresh doubled minimum. In both
cases use successive pairs in increasing order for the surrounding
operation. Thus $t\ge a_0+4$ suffices.

## 2. Two high letters with one missing copy each

Now let $k\ge3$. Build $X,B_i$ by the recipe on disjoint low labels.
We may permute factors, putting a three first if available. We arrange
that two high letters $h_1>h_2$ each need just one more occurrence.
The remaining deficits are on low labels only. All new intermediate
letters in the next step lie strictly between these two groups.

* Normally take $P=z_0^{k-1}$ with $z_0<u$. Replace the maxima in
  selected $B_i$ by $u$, supplying exactly $k-3$ further copies of $u$.
  Each available weight is one or two, the latter precisely for
  $a_i=3$. If $k$ is odd the required sum is even. If $k$ is even
  and some factor differs from three, at least one unit weight is
  available by the ordering. In either case take as many twos as
  possible without exceeding the sum and finish with ones. There
  are $k-1$ weights, so this works. Put $h_1=u,h_2=z_0$.
* When $k$ is even and every factor is three, all $B_i$ are equal
  pairs internally. Choose $w_0<z_0<q<u$ above the low letters.
  Set $P=[z_0^{k-1},w_0^k]_q$. Use $(k-2)/2$ blocks equal to $u^2$
  and another $(k-2)/2$ equal to $q^2$, leaving one low pair.
  Now $u,w_0$ are complete and $h_1=q,h_2=z_0$ need one each.

In both cases $P$ ends above the intermediate letters. Let $d$ be
the number of low labels still missing copies and $D$ the total
number of missing low copies. Each of these $d$ labels will form
a single constant word of the required positive length.

## 3. Simultaneous completion

We construct $R$ of any length
$$
 L\ge L_0=D+d+2k+k(2k+1)
$$
together with a suitable $C$. Thus a sufficient bound is
$t\ge |P|+2+a_0+L_0$. Let $s\ge d+2k$ and choose
$h_2>y_1>\cdots>y_s$ above all low labels. Each $y_i$ will occur once
as a root in $R$, once as a root in $C$ and $k-2$ times in a constant
subword of $C$. Further fresh labels used for constant subwords lie
above all low labels and below $y_s$. We can always relabel by ranks.

Construct $R$ by starting with a fresh run of length $k$ and successively
joining a right constant subword at each root $y_s,y_{s-1},\ldots,y_1$
in this order. There are $s$ right subwords. Use $d$ of them to
supply the missing low copies. Initially give each remaining right
subword a distinct fresh letter repeated $k$ times. Choose the starting
run's label higher than all right subwords. The join condition holds
at the first join and at every subsequent one. The initial length is
$$
 M(s)=s+D+k(s+1-d).
$$
We can reduce it by $kj$ for any $0\le j\le k$. Use $2j$ of the
fresh right subwords in disjoint pairs, putting one new letter once
in one member of a pair and $k-1$ times in the other. There are enough
subwords since $s-d\ge2k$. Every such label is complete in $R$.

Choose the smallest $s\ge d+2k$ with $M(s)\ge L$ and
$s\equiv L-D\pmod k$. Since $M(d+2k)=L_0$ and $M(s+1)-M(s)=k+1$,
we have $0\le M(s)-L<k(k+1)$ and the difference is a multiple of
$k$. Therefore the required $j$ exists. This step covers every
integer in the tail, including every residue class.

Finally put $(r_1,\ldots,r_{s+2})=(h_1,h_2,y_1,\ldots,y_s)$.
Choose three new constant runs $E_1,E_2,E_3$ of length $k$ on
distinct letters below $y_s$, with $E_3$ above $E_2$. Set
$$
 C_{s+2}=[E_3,E_2]_{r_{s+2}},\qquad
 C_{s+1}=[C_{s+2},E_1]_{r_{s+1}},\qquad
 C_i=[C_{i+1},y_i^{k-2}]_{r_i}\quad(i=s,\ldots,1).
$$
The last join rule works because $r_i>r_{i+1}>r_{i+2}=y_i$.
Thus $C=C_1$ is tight. The one-level separation between the root
$y_i$ and its repeated copies in another branch permits strict
inequalities even though the label recurs. This supplies the last
copies of both high letters and completes each intermediate letter.
The two outer letters $v,m$ each occur $k$ times by construction.
Equation (1) now proves the claim. $\square$
