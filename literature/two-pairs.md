# The minimum number of doubled labels for simultaneous hare and tortoise jets

Research draft for Rudik Rompich, developed with OpenAI Codex. These are proof candidates pending independent review. Use the [weak-cut conventions](universal.md) and the [permutation theorem](permutation-jets.md).

**Theorem.** Fix $m\ge2$ and $k\ge1$. Among words of length $n$ with no label appearing more than twice, the minimum number of doubled labels needed to realize every ordered pair of jets modulo $(m,u^{k+1})$ at all sufficiently large exact lengths is
$$
 \begin{cases}
 1 & m\text{ odd},\\
 2 & m\text{ even}.
 \end{cases}
$$
In both cases all witnesses can have positive integer hare and tortoise fertilities. For even $m$ one doubled label fails at **every** length. For odd $m$ the same conclusion on the minimum holds at $k=0$. At $k=0$ and even $m$, one doubled label already fails at every even length, so two are again necessary for universality at every sufficiently large length.

The upper constructions use a bounded number of permutation jets through order at most $k+8$. Hence the [linear permutation bound](permutation-linear.md) gives a sufficient length $C_m(k+1)$. The [quadratic bound](permutation-quadratic.md) alone gives $C'_m(k+1)^2$. Even without multiplicity restrictions one needs $n\ge k+2$ to realize the zero jet, since the nonempty-cut polynomial is monic of degree $n-1$ and the coordinate change preserves vanishing order.

See also [the precise one-double image](one-double-image.md).

## 1. The obstruction with one doubled label

Without any repeated label the maps coincide. We claim that when one label appears twice and all others once, the difference of the two series modulo two obeys exactly the same necessary parity condition as a permutation series.

First, on every such word of even length, the hare and tortoise counts have equal parity. Induct on even length. Both vanish if the last letter is below the maximum. If the maximum occurs once, remove it and consider the two input slots. The two cuts with an empty slot cancel modulo two in each channel. For a cut with both slots nonempty, the even-length child has even count if a permutation, or equal parities by induction if it contains the double. In the latter case the other child is a permutation. This proves equal product parities.

If the maximum is repeated the word is $A x B x$ with $x$ above both permutations $A,B$. For nonempty $B$ the hare count is zero, while the tortoise count is the product of the counts of the permutations $Ax$ and $B$. Both could be odd only if both lengths were odd, contradicting the even length of $AxBx$. For empty $B$ and nonempty $A$, the two counts use three or two weak slots of the even-length permutation $A$. Modulo two only partitions with exactly two nonempty pieces of odd lengths contribute. Each has multiplicity three or one respectively. The word $xx$ itself has both counts one.

Now consider the difference of the nonempty cut polynomials. Terms separating the repeated copies cancel, and in any surviving term every piece must have odd length by the preceding paragraph. With $z=(1-u)^{-1}$ and $v=u^2$, passing to weak cuts by $z^2P(uz)$ shows that the difference belongs modulo two to
$$
 \mathbb F_2[[v]]\quad(n\text{ odd}),\qquad
 uz\mathbb F_2[[v]]\quad(n\text{ even}).
$$
Thus its linear coefficient vanishes for odd $n$, and its constant vanishes for even $n$. This proves the lower bounds.

## 2. Two identities

Work with formal series over $R=\mathbb Z/m\mathbb Z$. Write $\delta F=(F-F(0))/u$ and $L=z\delta$. We use letters $A,B,C,D$ both for permutation words and for their series. Multiplication is a separated join with a fresh maximum, using disjoint alphabets ordered in decreasing blocks. A fresh maximum appended alone acts by $L$. The following pairs are ordered as tortoise first, hare second.

For a common permutation prefix $A$ followed by two copies of a fresh maximum $x$, the pair is
$$
 G(Axx)=(z^2\delta A,\ z\delta^2 A+u z^2\delta A).                    \tag{1}
$$
Indeed the first piece containing $x$ either contains both copies, offering two slots at capacity one and three slots at capacity two, or contains just one, with the second copy in a later slot. The latter contribution is $u z^2\delta A$ in both cases. The former contributes $z\delta A$ or $z\delta^2 A$. Adding gives (1).

For an arbitrary nonempty prefix $W$ and a nonempty permutation $B$ on lower labels than a fresh maximum $y$,
$$
 G(WyBy)=\big(L(G_T(W))B,\ L(G_H(W))(B-B(0))\big).                   \tag{2}
$$
The first formula is the repeated-maximum identity for tortoise. For hare the boundary after the first $y$ is forced by separated maxima. This gives $(u/z)L(G_H(W)) L(B)$, as claimed.

Both formulas describe untruncated series. Each lift costs one degree when working at finite precision, and the pair in (1) costs at most two. The operation $L^r$ is triangular with leading input coefficient $[u^{i+r}]$ at output index $i$. Thus before $r$ final lifts we can choose the first $r$ coefficients of each channel freely and solve successively for any desired output.

## 3. One double at odd modulus

Precede the requested jets by one final lift, choosing the pre-lift targets $T,H$ with constants $1,0$ respectively. Set
$$
 P=T-H,\qquad B=T/P,\qquad A=1+uz^{-1}P.
$$
Then $L(A)=P$ and $B(0)=1$, so (2) gives precisely $T,H$ on $AyBy$. The last lift gives the requested pair. The odd-modulus permutation theorem allows both permutations at arbitrary sufficiently large lengths, so they can sum to $n-3$.

## 4. Two doubles at every modulus

Choose $r=4$ when $n$ is odd and $r=5$ when $n$ is even. Prescribe the pre-lift targets $T,H$ so that
$$
 T\equiv z^2(1+u),\qquad H\equiv u^2z^2(1+u)\pmod{u^4}.
$$
For $r=5$ choose the fifth coefficient arbitrarily in each channel. Solve through degree $k+r$ by triangularity and extend with arbitrary higher coefficients. Write
$$
 T=z^2(E+uO),\qquad H=u^2z^2(F+uG),\qquad E,O,F,G\in R[[v]],
$$
where all four constant terms are one. Define even units
$$
 U=1+v O/E,\qquad B=(1-v G/O)^{-1},\qquad
 D=E/B,\qquad W=BG/O,
$$
and put $V=F/(WD)-1$. Thus
$$
 (U-1)/v=O/E,\qquad B-1=vW.
$$
Choose the other two permutation series to be
$$
 C=z^{-2}U-vV,\qquad A=u z^{-1}U/C.
$$
All divisions here are by units. The series $B,D$ are even and $C$ is even modulo two when $m$ is even. Also $A\in uz\mathbb F_2[[v]]$ after reduction modulo two, since $z^{-2}$ then has only even powers. Therefore use the permutation theorem to choose $A$ at any sufficiently large **even** length, and $B,C,D$ at any sufficiently large **odd** lengths.

Join $Axx$ to $C$ to obtain a word $P$. Put $J=\delta A=z^{-1}U/C$. Equation (1) gives
$$
 G_T(P)=z^2JC=zU,\qquad
 G_H(P)-G_T(P)=z(\delta J-J)C
   =\frac{z^{-1}U-zC}{u}=zu V.
$$
Apply (2) to $PyBy$ and join the result to $D$. With $U'=(U-1)/v$ (a shift, not a derivative), the two resulting series are
$$
 \begin{aligned}
 z^2(1+uU')BD&=z^2(E+uO),\\
 z^2(1+V+uU')(B-1)D&=u^2 z^2(F+uG).
 \end{aligned}
$$
Indeed $BD=E$, $U'BD=O$, $U'WD=G$ and $(1+V)WD=F$. The final $r$ lifts now give the requested jets.

The word has two doubled labels $x,y$ and all other labels single. Its length is the sum of the four permutation lengths plus $6+r$, accounting for two doubles, two joining maxima and the final lifts. The chosen parities permit every sufficiently large $n$. The four permutation jets are needed only through degree $k+r+3$, using two shifts in (1) and one in (2). In both constructions the hare count vanishes immediately after (2), but its linear coefficient is positive as an integer because $B$ is positive and nonempty. The next lift gives positive hare count. Tortoise counts and all later counts are positive by the product and lift rules.

## Checks

The [script](two_pairs.py) tests the series formulas at composite and prime moduli. It verifies the two repeated-maximum identities by inverse recursion and checks the one-double parity obstruction on small words. See [the transcript](two_pairs.txt).

    python3 -EB two_pairs.py | diff -u two_pairs.txt -
