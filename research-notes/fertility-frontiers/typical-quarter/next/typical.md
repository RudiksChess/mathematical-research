# A uniform quartic lower bound for prime rows

**Local computer-assisted research draft.** This is a worst-case result. The construction works on every sufficiently large prime, even if none of the proposed analytic estimates for typical primes is used.

## Statement

For a finite word the hare map splits the input at its first maximum and the tortoise at its last maximum, recursively processes both sides and appends the maximum. Both maps fix the empty word. Let $H,T$ count preimages, let $D_F(W)=\sum_{UV=W}F(U)F(V)$ for $F=H,T$, and write $D=D_H$. The row $\mathcal J_n$ consists of all distinct $T(w)$ for words $w$ with $H(w)=n$ in which each letter occurs exactly twice. Define the smaller set
$$
 \mathcal B_n=\{T(U): D(U)=n,\ H(U)T(U)>0,\ U\ne\varnothing,\text{ every letter occurs at most twice}\}.
$$

**Theorem.** There are absolute constants $c,C>0$ such that for every sufficiently large integer $n$ coprime to $2M$, where
$$
 M=27\cdot25\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29=145568097675,
$$
one has
$$
 |\mathcal J_n\cap [c n^4,C n^4]|\ \ge\
 |\mathcal B_n\cap [c n^4,C n^4]|\ \gg\ n^4/(\log n)^3.
$$
In particular this holds for **every sufficiently large prime**, with no exceptional set. It gives uniform lower logarithmic exponents at least four for both width and maximum. It does not claim superpolynomial minimum growth.

## Word operations

Put $z=(1-u)^{-1}$ and $G_W=\sum_{j\ge0} C_j(W)u^j$, where $C_j$ sums the products of hare counts over all splits into $j+1$ consecutive pieces, allowing empty pieces. In particular $C_0=H$ and $C_1=D$. Write $S_i$ for series truncation dropping the first $i$ coefficients and shifting down.

Every nonempty output ends in its maximum. All copies of the maximum are terminal for hare. For a new maximum $m$ above $W$, the counts of $Wm^r$ for $r\ge1$ are $C_r(W)$ for hare and $D_T(W)$ for tortoise. Indeed split an input at the $r$ maxima. Hare processes all $r+1$ interstitial words separately before emitting the maxima. Tortoise emits a maximum after the first two words and then after each remaining word, forcing all words after the first two to be empty. The decompositions are recovered by splitting at the maxima.

The following identities will generate a finite list of labels:
$$
 G_{Wm}=L(G_W)=z S_1 G_W,\qquad
 G_{Wmm}=B(G_W)=z S_2G_W +u z^2 S_1G_W.
$$
In a weak split remove trailing empty slots. The last nonempty slot containing one or two maxima contributes an extra one or two cuts of the part preceding those maxima, by the inverse rules above. The factor $z$ counts the removed slots. If the two maxima occupy distinct slots, the last one must be a singleton and the preceding slots form a split of $Wm$, giving $u z G_{Wm}$.

Whenever no hare-positive interval crosses a boundary $P|Q$, one has $G_{PQ}=(u/z)G_PG_Q$. The final nonempty slot of $P$ removes the trailing factor $z$ and the compulsory cut contributes $u$. Descending disjoint alphabets guarantee this condition for both rules. Appending a fresh maximum to two such blocks multiplies their series, hence also their counts. Appending two fresh equal maxima to three forced blocks multiplies their hare series with the correction $C=1-u+u^2$, by substituting $(u/z)^2$ times the product into $B$. Singletons and doubled letters have series $z^2,z^3$ by distributing their letters over slots. Thus tight words, with both series $z^s$ for any $s\ge2$, are obtained using products.

A **donor** is $V=Yv$ with $v$ a fresh maximum, $Y$ nonempty and $H(Y)T(Y)>0$. A label is the pair $(a,d)$ where $a=H(V)$, $d=D(V)\bmod a$. A positive prefix $Y$ with $G_Y=P$ gives $a=[u]P,\ d=[u^2]P\bmod a$. We always maintain multiplicities at most two.

Here is the extra constructor. If $V=Yv$ is a donor and $P$ another positive word for both maps on a higher disjoint alphabet, form
$$
 P\,v\,Yv\,mm
$$
with $m$ above all earlier letters. The two interior hare boundaries are forced, since a piece starting at the extra $v$ and crossing into $Yv$ either ends too low or contains separated maxima. Thus the hare series is $z^2 C G_PG_V$. The word is positive for tortoise as $P|vYv$ is a positive cut. In fact $T(vYv)=T(Y)$, by splitting the input at both maxima.

## A finite certificate

[uniform_labels.py](uniform_labels.py) generates a sufficient set of odd labels. Each state is an initial coefficient vector of a positive word for both maps, together with a flag certifying a donor realization if true. Start with a singleton and a doubled letter. From any state use $L$ or $B$, setting the flag on the former. From two states on descending disjoint alphabets of series product $V$, use one of
$$
 V,\qquad B((u/z)V),\qquad z^2 C V
$$
where the last requires a donor flag on one input. These correspond to one or two fresh maxima after a pair, and the extra constructor respectively. The first two have positive tortoise counts by the cut between the blocks. Clear the flag for each of the three. The series multiplier in the last rule is also $z(1+u^2z)$, the form used in the script.

With $b=[u]P\le1000$, retain $3+2\lfloor\log_2(1000/b)\rfloor$ coefficients. A lift discards at most two coefficients. Its new first-order coefficient is at least $2b$ since the output is positive of count at least $b$ and both end cuts contribute. A series product has first-order coefficient $x$ at least as large as either input's. Apply the second pair rule only if its final first-order coefficient is at least $2x$. The last rule needs no extra precision. Truncation and pruning cannot introduce an unattainable label. Keeping a true flag on a merged vector simply chooses the donor witness. Completeness of the list is unnecessary.

The certificate gives 2,127 unit offsets over 112 odd moduli dividing $M$. Every unit $r\bmod M$ satisfies, for some three pairwise coprime such moduli $a_i$ with eligible offsets $d_i$,
$$
 r\equiv \sum_{i=1}^3 (A/a_i)d_i\pmod A,\qquad A=a_1a_2a_3.
$$
[uniform_cover.cpp](uniform_cover.cpp) tests each triple by the equivalent three local conditions $r\bmod a_i\in(A/a_i)S_{a_i}$, with $S_{a_i}$ the generated residue set. Begin with the sole class modulo one. For each factor $p$ of the displayed product for $M$, extend a surviving class $x\bmod m$ to every $x+jm$ for $0\le j<p$. Discard nonunits and check all triples newly satisfying $A\mid mp$. Discard covered classes. Previously covered classes stay covered on extension, so induction is exhaustive. All decisions use integer arithmetic. The floating-point sort changes only the order of tests. The [transcript](uniform_cover.txt) gives survivor counts
$$
 18,\ 360,\ 2160,\ 18990,\ 122706,\ 384821,\ 106115,\ 966,\ 0 .
$$
The [independent short checks](uniform_checks.py) test the five constructors on concrete words with the binary inverse recurrence, including 49 ordered pairs and six wrap depths. Reproduce from this directory with Python 3.9+ and C++17.

    python3 -B uniform_checks.py
    c++ -O3 -std=c++17 uniform_cover.cpp -o /tmp/verify-uniform-cover
    python3 uniform_labels.py | /tmp/verify-uniform-cover | diff -u uniform_cover.txt -

## From a cover to quartic growth

Take $r=n/2\bmod M$, possible because $M$ is odd. Use the triple given by the cover and a fourth donor $12$ with $a_4=2$, $D=5$. Write $A'=2A$ and
$$
 D_*=\sum_{i=1}^4(A'/a_i)D(V_i).
$$
Then $n\equiv D_*\pmod {A'}$ by the three odd congruences and parity.

For each donor $V=Yv$, replace it by $vYvm$ with $m$ fresh. Its hare series gains $z^2$ by the forced boundary. Its tortoise count gains $2T(Y)$ because in $D_T(vYv)$ the two end cuts contribute $T(Y)$ each and the only possible proper cut is $v|Yv$. Its new prefix still has tortoise count $T(Y)$ and the hare boundary means the new prefix need not be hare-positive. Further wraps require only this tortoise property, a nonempty prefix and a unique terminal maximum, all preserved. Thus after $k_i$ wraps, the $i$th tortoise count is $t_i+b_i k_i$ where $t_i=T(V_i)$ and $b_i=2T(Y_i)>0$.

Join the four wrapped words by separated binary products and include a tight factor of exponent
$$
 s=(n-D_*)/A'-2\sum_i k_i .
$$
Taking $L=\lfloor n/(32A')\rfloor$ and $0\le k_i\le L$ gives $s\ge2$ for sufficiently large $n$ uniformly over the finite witness list. The resulting word $U$ has $H(U)=A'$, $D(U)=n$ and $T(U)=\prod_i(t_i+b_i k_i)$.

For $i=1,2,3$ choose independently a prime $q_i\in(L/4,L/2]$. For large $L$, each exceeds every $b_i$. Take the unique $k_i\in(L/2,L/2+q_i]$ in the class $-t_i/b_i\bmod q_i$. Then $t_i+b_i k_i$ is divisible by $q_i$ with bounded cofactor. Let $L/2<k_4\le L$ be arbitrary. The product lies between fixed positive multiples of $n^4$. There are $\gg L^4/(\log L)^3$ choices by the prime number theorem. A given product contains at most four prime factors above $L/4$, with multiplicity, for all sufficiently large $L$ by its $O(L^4)$ upper bound. Thus it admits at most $4^3$ ordered prime triples. These determine the first three factors and division recovers the fourth, hence $k_4$. This proves the asserted count.

Finally realize $(D(U),T(U))$ on a double-occurrence word $xUxCyy$ with new maxima $x<y$. The tight block $C$ uses the singleton labels of $U$ exactly once, adding a fresh doubled minimum when there are an even number. Start with the smallest singleton if odd, otherwise the doubled minimum. Surround it successively by pairs of the remaining letters taken in increasing order, putting the larger one last. This gives both counts one by the binary join. Removing $yy$ leaves three forced hare pieces $x|Ux|C$ and the only possible tortoise split $xUx|C$. The middle counts are $H(Ux)=D(U)$ and $T(xUx)=T(U)$, proving the claim.

**Provenance.** Built with OpenAI Codex. The wrap and completion operations follow the existing project manuscripts. The new step is the odd triple cover followed by the free parity factor. No independent novelty determination or peer review is claimed.
