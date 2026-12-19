# A large square of pairs with near-square-root witnesses

Research note for Rudik Rompich. Proof candidate awaiting independent review.
Developed with OpenAI Codex. The main new ingredients are a second inventory
with tortoise count **exactly one**, and an asymmetric coupling of two
congruence sieves. The asymptotic result uses earlier technical arguments,
itemized in §5. No external verification or priority claim is implied.

**Claim.** Given any $\epsilon>0$, there is an $\eta>0$ such that for all
large $X$ one can remove $O_\epsilon(X^{1-\eta})$ integers from
$[1,X]\cap\mathbb Z$ and realize **every ordered pair** of the remaining
integers as $(H(w),T(w))$ on a double-occurrence word of length at most
$X^{1/2+\epsilon}$. The word can vary with the pair.

In particular this gives a power saving for exceptions on the prime
diagonal, and on every permutation graph in the square. For primes use the
same absolute exception bound, then the prime number theorem to obtain a
relative bound. This would improve [the prior estimate](../../round5/pairs.md)
both in the exceptional set and in length. It leaves the cofinite diagonal
and the typical-quarter problem open.

## 1. Word algebra and the two inputs

For $F=H,T$, the empty word has count one, a nonempty output ends at
its maximum, and
$$
 F(Wv)=\sum_{AB=W}F(A)F(B)
$$
when $v$ is a maximum. In the hare sum require $v\notin A$, in the
tortoise sum $v\notin B$. Indeed a sorting input splits at its first or
last maximum respectively. Its left and right output lengths recover
the cut, and the maps preserve the multiset of letters.

Let $G=\sum_{j\ge0}C_j u^j$ where $C_j$ sums products of counts over
all weak factorizations into $j+1$ consecutive parts, empties allowed.
Write $z=(1-u)^{-1}$ and $b=F$, $D=C_1$, $E=C_2$. In arguments involving
both rules write $D_H,D_T$. Every alphabet is chosen disjointly and
relabeled increasingly unless we explicitly match terminal maxima.
All multiplicities are at most two before final completion.

Appending a fresh maximum acts by $L(G)=z(G-b)/u$. Removing the last
maximum from its piece gives an extra cut, with arbitrary trailing empty
slots. If no positive interval can cross the boundary $A|B$, then
$G_{AB}=(u/z)G_A G_B$, by putting the compulsory cut immediately after
the last nonempty piece on the left. Thus the **join** $ABm$ with $m$
fresh above the two nonempty blocks multiplies series. This works for
both rules if the last letter of $A$ exceeds all of $B$. Tight words
with both series $z^j$ and length $j-1$ exist for all $j\ge2$. Start
with a singleton or doubleton of equal letters and repeatedly join a
higher singleton on the left. In fact a prescribed odd set of singletons
or an even set together with a new doubled minimum can be used, starting
at the bottom and taking successive pairs as left letter and top letter.
A strict shift by $j\ge2$ joins with a tight block, multiplying by $z^j$.

A **record** has a nonempty realizing word and a distinct pair
$(b,D\bmod b)$ for its hare series with $b\ge2$, $(b,D)=1$. Require the
series to be a monic nonnegative integer polynomial in $z$ of positive
variance, where the exponent distribution has mass $[z^i]G/b$ at $i$.
Use the following two inputs for every sufficiently large $Y$.

* **Common records.** Both series coincide.
* **Quiet records.** The tortoise count is one.

In each inventory require length and degree at most $Y$, $b\le Y$
and reciprocal mass $\sum 1/b\ge Y^\delta$ for one fixed $\delta>0$.
We can decrease $\delta$ below $1/2$. Sections 2–4 prove the claim
assuming these inputs. Section 5 gives a proof route for both inventories.

For a record, put
$$
 N_b=2bE-D(D+b)=b^2\operatorname{Var}(i)>0.
$$
The subscript stands for the entire record, not just the count. We have
$N_b\le Y^4$, $\gcd(b,N_b)=1$, $D\le Y^2$. Shift by $(q-D)/b\ge2$
and lift with a fresh maximum. The count is $q$ and the binary sum $d_q$
satisfies
$$
 2b d_q=q^2+3bq+N_b . \tag{1}
$$
This follows by expanding $z^jG$ through degree two in $u$. For each
distinct $N_b/b$ retain just one record. A common fraction forces the
same $b$ by reduced denominators and $D^2\equiv-N_b\bmod b$. The
number of such unit square roots is $\le 2^{1+\omega(b)}=Y^{o(1)}$,
by CRT and the prime-power square-root count. Hence the mass loss is
subpolynomial. We use these thinned inventories below.

## 2. One congruence sieve with an external parameter

We allow the lifting modulus to satisfy a second congruence. We
give the details since the two applications are on very different scales.
This adapts the [rough lift variance calculation](../../round17/prime-transfer.md).

Take $Q=X^\alpha$, $0.4\le\alpha<1/2$, and a thinned collection as
above with $Y=X^\beta$, $0<\beta\le1/100$. Let $h\le Y$,
$r\bmod h$ a unit and $W=\sum1/b$ over the subcollection coprime to
$h$, with $W\ge Y^{\delta/2}$. Modulus one is allowed. For every such
record take all $Q<q\le2Q$ satisfying
$$
 q\equiv D\bmod b,\qquad q\equiv r\bmod h,
 \qquad p\mid q\Rightarrow p>Q^\theta
$$
with sufficiently small absolute $\theta>0$ and $p$ prime. Let $f(x)$
count the hits $x\equiv d_q\bmod q$ on a fixed residue class modulo
$h$ inside $[1,X]$. The lift is available since $Q\gg Y^2$. For
$\mu=\sum_{b,q}1/q$ we have
$$
 \mu\gg W/(h\log Q),\qquad
 \Pr(f=0)\ll (\log X)^3
 \big(h/W+Q^{-\theta}+Y^4/Q+h Q^2/X\big). \tag{2}
$$
Probabilities refer to a uniform integer on the specified class.

Here are details of the rough sieve. The progression modulo $bh$ is
reduced. Sieve divisibility by primes outside $bh$ through $Z=Q^\theta$,
partitioned into bands $(Z^{2^{-j-1}}, Z^{2^{-j}}]$ for $j\ge0$.
Each band has bounded reciprocal sum by Mertens' theorem and its local
sieving product is bounded below by an absolute constant. Use upper and
lower inclusion-exclusion truncations $U_j,L_j$ through orders
$2(K+j)$ and $2(K+j)+1$. For the band avoidance indicator $I_j$,
$$
 \prod I_j\ge\prod U_j-\sum_j(U_j-L_j)\prod_{i\ne j}U_i .
$$
This follows by telescoping since $U_j\ge I_j\ge0$ and $I_j\ge L_j$.
Replacing divisibility by $d$ with density $1/d$ makes the bands
independent. The difference on band $j$ has average at most
$C^{2(K+j)+1}/(2(K+j)+1)!$. Thus a fixed large $K$ leaves at least
half the full product, which is $\gg1/\log Q$. Every term uses
$d\le Z^{C'}$ for $C'=\sum_j(2(K+j)+1)2^{-j}<\infty$. In each product
$d$ fixes the selected primes. The CRT rounding errors total
$O((1+\log\log Z) Z^{C'})$, negligible compared to $Q/(bh\log Q)$
if $\theta C'<1/4$. This proves the lower mean estimate.

Summing probabilities over complete periods gives mean $\mu$. For
a pair of hits with moduli $q,q'$ the intersection probability is
$g/(qq')$ if compatible, zero otherwise, $g=(q,q')$. This uses
$\gcd(h,qq')=1$ so restricting $x$ modulo $h$ has no other effect.
There are $\ll QW/h$ hits by CRT. The total rounding error in the
average of $(f-\mu)^2$ is $\ll (QW/h)^2 h/X$. Pairs with $g=1$
give zero covariance on full periods.

For different records and $g>1$, compatibility implies by (1)
$g\mid b'N_b-bN_{b'}\ne0$. The integer is $O(Y^5)$ in magnitude.
There are only $O_\theta(1)$ possible rough divisors $g$, and each
is $>Q^\theta$. Since $(g,bb'h)=1$, a fixed such divisor costs at most
$$
 \frac{g}{Q^2}\Big(\frac Q{bhg}+1\Big)
                  \Big(\frac Q{b'hg}+1\Big)
 \ll\frac{Q^{-\theta}+Y^4/Q}{bb'h^2}.
$$
For identical records the diagonal costs $O(1/(bh))$. If $q\ne q'$
then $g\le Q/(bh)$, since $q-q'$ is a multiple of $bhg$. Summing
$O(1/(b^2h^2g))$ up to that threshold costs $O(\log Q/(bh))$.
Summing and dividing by $\mu^2$ gives (2). Multiplicities of the same
hit cause no difficulty, as we kept them in the second moment.
## 3. Choosing the two records independently

Let $0<e=\min(\epsilon/4,1/40)$, $A=X^{1/2-3e}$,
$B=X^{1/2-e}$, $Y=X^{1/100}$. Choose $\lambda>0$ so small that
$$
 10\lambda<\min(\delta/200,\,0.4\theta,\,e,\,1/100),
 \qquad H_*=X^\lambda,\qquad Y_0=X^{\lambda/10}.
$$
Discard integers below $X^{1-e}$. For the **second** coordinate $m$,
apply (2) to common records at $Y_0$, $Q=B$, $h=1$. Apart from
$O(X^{1-\eta_1})$ exceptions, some common record $(b,D)$ and a lift
$\ell\in(B,2B]$ give $m\equiv d_\ell\bmod\ell$. Fix one choice per
surviving $m$.

For the **first** coordinate $n$, use the quiet records at $Y$. For
every $H_*<h\le2H_*$ retaining mass $\ge Y^{\delta/2}$ and every
unit $r\bmod h$, (2) with $Q=A$ gives, except for a proportion
$O(X^{-4\lambda})$ of integers, a quiet record with lift $a\in(A,2A]$
such that
$$
 a\equiv r\bmod h,\qquad n\equiv h d_a\bmod a. \tag{3}
$$
Indeed in each class of $n$ modulo $h$ the single-hit condition is
$n\equiv h d_a\bmod a$. The very same variance proof applies because
multiplying the target residue by $h$ preserves compatibility modulo
every gcd. The estimates on $\lambda$ absorb all logarithms in (2).
Summing the proportions over $O(H_*^2)$ choices of $h,r$ leaves
$O(X^{1-2\lambda})$ exceptional first coordinates. Thus (3) works for
all admissible $h,r$ simultaneously on the retained set.

Fix any two surviving coordinates. We can choose an $h$ as above with
$$
 h\equiv D\bmod b,\qquad \gcd(h,2nN_b)=1 .
$$
Indeed for any one quiet record of count $c$ impose also $(h,c)=1$.
Inclusion-exclusion against $2nN_b c$ with primes dividing $b$ omitted
gives at least $(H_*/b)X^{-o(1)}$ choices. The main term has the Euler
product over those primes and the error is $O(2^{\omega(2nN_b c)})$.
The main term dominates since $b\le Y_0$ and all involved integers
are polynomial in $X$. Sum with weights $1/c$ over the quiet records
and divide by the $O(H_*/b)$ candidates. Some admissible $h$ retains
mass $\ge Y^{\delta-o(1)}$. By (1) $d_h$ is a unit modulo $h$.
Choose $r=n/d_h\bmod h$ in (3). In particular $a$ and $h$ are
coprime. We have achieved
$$
 m\equiv d_\ell\bmod\ell,\qquad
 n\equiv a d_h+h d_a\bmod ah. \tag{4}
$$
The auxiliary integer $h$ is the link between the two otherwise separate
constructions. No distribution theorem for primes in variable
progressions is required.

## 4. Making the common target

When $v$ exceeds $U,V$, the tortoise series of $UvVv$ equals the
product of those of $Uv$ and $V$. Indeed the contribution with both
copies together is $G_{Uv} T(V)$, since the last nonempty piece must
contain both maxima and splits uniquely at the first. With the maxima
apart the contribution is $(u/z)G_{Uv}G_{Vv}$, giving the identity by
the fresh lift rule. Hare-positive intervals cannot cross $Uv|Vv$
when $V$ is nonempty, since they end too low or have separated maxima.

Thus for a word ending at a unique maximum with nonempty prefix, put a
tight word on its left, identify the two terminal maxima and append a
fresh maximum. This multiplies the hare series and the **truncated**
tortoise series (delete the terminal maximum in both words before
comparing) by $z^j$, where $j$ is one plus the tight word's length.
The tight words with $j=2,5$ have unique terminal maxima, so any
increment $j\ge4$ is possible by composing these shared shifts.

Lift the common record to $h$ to get a word with both binary sums
$d_h$. Apply the shared shift $(\ell-h)/b$ to obtain $Q$. Its
full hare count and binary sum are $h,d_h+h(\ell-h)/b$. Its
tortoise series equals that of the direct lift to $\ell$, since
deleting the terminal maximum leaves total shift $(\ell-D)/b$.
Set $s=(m-d_\ell)/\ell$. Lift the quiet record to $a$ giving $P_0$.
Its truncation has tortoise series $z^{|P_0|}$ since any word with
tortoise count one has this tight series with exponent length plus
one. For our quiet recipes this fact also follows directly by
induction, see §5. Apply the shared shift $s-|P_0|$ to form $P$.
Then $T(P^-)=1$, $D_T(P^-)=s$, $H(P)=a$, and $D_H(P)\equiv d_a\bmod a$.

Match the two terminal maxima of $Q,P$ and append a fresh maximum
to the concatenation to form $V$. The identities just proved give
$$
 H(V)=ah,\quad D_H(V)=a D_H(Q)+h D_H(P),\qquad
 T(V)=d_\ell+\ell s=m.
$$
By (4) the integer $j=(n-D_H(V))/(ah)$ is integral. Join $V$ to
a lower tight block with series $z^j$ giving $U$. Thus $D_H(U)=n$
and $T(U)=m$. Complete the remaining singletons of $U$ with a tight
word $C$ as in §1. For fresh $x<y$ above everything set $w=xUxCyy$.
The hare rule at $yy$ gives three factors of $xUxC$. The boundaries
$x|Ux|C$ are uncrossable, forcing exactly those factors and count
$D_H(U)$. For tortoise the second $y$ forces the last cut after the
first, leaving a two-piece sum on $xUxC$. The only contributing cut
is $xUx|C$, giving $T(xUx)=T(U)$. The word is double-occurrence.

All shifts and bounds used here hold uniformly. From (1) we have
$d_\ell=O(B^2)=o(m)$, $d_h=O(H_*^2)$, $d_a=O(A^2)$. Also
$|Q|=O(B)$, $|P_0|=O(A)$ and
$X^{1/2}\ll s\le X^{1/2+e}$. Hence both shared shifts exceed four.
The estimate
$$
 D_H(V)\ll ah(H_*+B+A+s)\ll X^{1-2e+\lambda}=o(n)
$$
ensures $j\ge2$, and $j\le X/A=X^{1/2+3e}$. Finally
$|w|\le 2(|Q|+s+j)+8\le X^{1/2+\epsilon}$ eventually.
Intersect the two sets of surviving coordinates to finish the proof
from the stated inventories.
## 5. Inventory argument, with inherited technical lemmas

This section reduces the two inputs to three earlier proof components. They
are internal research lemmas, not independently verified results. Their
roles are the modular-order chain estimate, the private-prime product
argument and the prime-power-box projection. The elementary argument
above also specifies exactly what survives if either inventory estimate
fails. In particular a power estimate for unrestricted hare records alone
does **not** imply the two hypotheses.

### A lift closed on tortoise count one

Let $K=z-1+z^{-1}=1+u^2z$, $S=z^3K$. For a word $Y$ with tight
tortoise series, first form $W=Yv$ with $v$ fresh. Take $v<x<m$
above the letters in $Y$ and form $x v W m m$. The hare series is
$S L(G_Y)$, and the tortoise series is tight. This is
[recipe C](../../round5/one-divisor.md). In detail, before $mm$ the
two hare boundaries $x|v|W$ are forced, so the hare series of this
prefix is $A=(u/z)^2 z^4 G_W$. Cuts keeping $mm$ together contribute
$z A/u^2$ by inserting two cuts on the last nonempty piece, allowing
trailing empty pieces. Cuts separating them contribute $uz L(A)=z^2A$.
The sum is $S G_W$. For tortoise the corresponding prefix has series
$(u/z)z^2 z^2G_Y=u z^3 G_Y$ by the repeated maximum rule. Appending
$m$ acts by $z/u$ and the repeat multiplies by $z$, so the new series
is $z^5G_Y$, as required by the five positions added.

We treat both inventories at once. For the common inventory use
$S=1$ and just the ordinary lift, for the quiet inventory use the $S$
above. Set
$$
 R=S L(z^2),\qquad P_0=S L(z^5),\qquad
 P_{i+1}=S L(z^{s_i}R^{e_i}P_i),\quad
 2\le s_i\le200,\quad e_i\in\{0,1\}.
$$
Here $R=z^2+z^3$ or $z^4+z^7$. The optional factor is a separated
join. Thus all steps preserve the required family. In either family
the polynomials are monic, nonnegative with positive terms at consecutive
degrees and nonzero at $-1$ for each $P_i$. Indeed $S L(z^j)$ in the
quiet case is $z^4+z^{j+5}+\sum_{i=6}^{j+3}z^i$ for $j\ge2$, and
all exponents entering the quiet recurrence for $P_{i+1}$ are at least six. The common case has the ordinary consecutive string of powers from two through $j+1$ for each lifted monomial. Nonvanishing at
$-1$ holds at $P_0$ by odd exponent, and at the next step since the
input to $L$ has terms of both parities. The lowest degree is fixed
at two or four. Knowing $P_{i+1}$ recovers the lift input $F$ through
$$
 F=[z^2](P_{i+1}/S)+(z-1)P_{i+1}/(Sz^2).
$$
Testing the simple zero of $R$ at $-1$ recovers $e_i$, then taking
the order at zero recovers $s_i$. This also works with arbitrarily
large restoration shifts.

### Many coprime full polynomials

At $u=1/50$ a step multiplies the evaluated polynomial by at most
$w=S z^{s+1} R^e/u$. Use independent letters of law proportional to
$1/w$. The normalizing sum is $>1.25$ in both cases by rational summation.
Thus the entropy exceeds the mean log weight. Conditional on $e$, the
shifts have the same finite law with consecutive support and maximal
atom $\rho<1$. At every prime, the expected order of $R^e$ at one is
less than $1/2$. Only prime two contributes and there the order is $e$.

Here is the precise adaptation of the [modular-order chain estimate](../../round11/survival.md#2-deterministic-drift-between-nonzero-evaluations),
§§2–4. The activation event is nonvanishing of $R^e P_i$ at one
modulo the prime. The recurrence on inactive steps is identical since
$S(1)=1$. In its equation (4) replace $a=(z-1)/z^2$ by
$(z-1)/(S z^2)$ and $M_i$ by $z^{s_i}R^{e_i}$. The denominator of
$a$ is a polynomial of degree at most six, a unit at one. Thus in a
window of length at most $2J$ the same rational uniqueness follows with
degree bound $2J(2000+6)$. Degrees at infinity of successive nonzero
terms strictly decrease since $\deg a<0$, so the forced-sum argument
is unchanged. To clear denominators in a window of length $J$ use
$z^{200J}(Sz^2)^J\prod R^{e_i}$ over the window. Its degree is at most
$214J$ and its coefficients after translation by one are positive
throughout, since $S=z^2(z^2-z+1)$ in the quiet case. Thus the same
coefficient gives the $O(n)$ candidate prime bound. The stopping-time
proof uses just these facts, bounded drift with positive mean, the atom
bound, and the $O(j^{-1/2})$ maximum point probability for a sum of
$j$ shifts. All hold here. Consequently after $n$ letters the order at
one modulo every prime is at most $2\lceil n^{1/4}\rceil$ with
probability tending to one.

Append that many lifts with $e=0$, sieving shifts in
$[n^{3500},2n^{3500}]$ against one forbidden residue for each prime
dividing $2N_b$ but not $b$. Such a shift exists by the band argument
of §2 with the forbidden residue in place of zero. For clarity, sieve through $n^4$ with
$K=50$ on bands.

For $v\ge4$ the sum of $\log p/p$ through $v$ is at most
$\log v+\vartheta(v)/v$, by $\lfloor v/p\rfloor\ge v/p-1$ in
$\log\lfloor v\rfloor!$, where $\vartheta(v)=\sum_{p\le v}\log p$.
As $\vartheta(v)\le v\log v$, the band sum is at most four. This also holds for $v<4$. Each local product is at
least $e^{-8}$, and $K=50$ gives
$\sum_{j\ge0} e^8 4^{101+2j}/(101+2j)!<1/2$. Here
$4\sum_j (101+2j)2^{-j}=824<3500$.
Since $\log N_b=O(n)$ inductively, the larger primes delete only
$O(n(n^{3500}/n^4+1))$ choices. Equation (1) shows the next output
acquires no new order of two or more, and existing positive orders
drop by one. The extra $S$ adds three times the lifted count to
the binary sum in the quiet case, preserving this test. Degree and
length increase by at most shift plus five, and each count ratio is
bounded by the prior degree plus shift. The cost in log count is
$O(n^{1/4}\log n)$. The new polynomial encodes the entire path by
the reversal above.

Using the law of large numbers on the log weight and on the log
probability, for some $\sigma>1,\kappa>0$ and all large $l$ this gives
$2^{\sigma l}$ different polynomials with counts between $2^{\kappa l}$
and $2^l$, coprime linear terms and degree and length at most $l^{4000}$.
Indeed take $n=\lfloor l/(\mathbb E\log_2 w+\nu)\rfloor$ with a small
positive $\nu$ less than one third of the entropy gap in bits. Typical
paths survive the order test with total probability tending to one.
Their count bound has slack to absorb the restoration cost and each step
at least doubles the count.

### Passing to the first residue

Apply the [private-prime product lemma](../../round17/private.md),
§§1–4, with these inputs and its shortened product length. For the
quiet case make every last lifted factor $S L(z^s P)$ rather than
$L(z^sP)$. The product is realized by separated joins. The extra
factor $S$ is **removed** before the resultant test. All competing
products have the same number $r'$ of factors, so the product Taylor
comparison permits cancellation of $S^{r'}$, a unit at one. Counts
are unchanged, common divisibility tests identical, and the degree
and length overhead is $O(r')$. The input $P$ is monic with consecutive
positive degrees, exactly the condition used to exclude common roots.
This yields exact records of order $k_0=\lfloor L^{1-1/40000}\rfloor$
at parameter $L$ with log cardinality at least $\sigma L/4-o(L)$,
log count at most $L/4$, log degree and log length $O(\log L)$, and
orders modulo every prime at most $k_0/2$. Logs here are in bits.

Apply the [prime-power-box projection](../../round17/rootadic.md) to
a fixed sufficiently large order $k$. Choose $1<\sigma<2$. If needed first thin the set to
log cardinality at most $L$. The one-step kernel is unchanged by
multiplication of its output by $S$, since $S(1)=1$. The proof's input
and output order tests are unchanged by the same observation. As
above positivity is preserved and the degree and length increase by
at most shift plus five. Thus the same argument bounds both logarithms
by $200 L/k^{3/2}+o(L)$ at the end. The log cardinality loss is at
most $600 L/\sqrt k+o(L)$ and the increase in log count at most
$400 L/\sqrt k+o(L)$. Choosing $k$ large enough relative to
$\sigma-1$ gives at least $Y^{1+d}$ distinct normalized unit records
through order $k$, with count, length and degree at most $Y$ for some
$d>0$ and every sufficiently large $Y$. Normalization identifies
series through order $k$ differing by an integral power of $z$.

For completeness descend from order $j\ge2$ to $j-1$ as follows.
Thin to $\lfloor Y^{1+d}\rfloor$ representatives, decreasing $d$
below $1/2$ if necessary. Lift to all $q\in(Y^4,2Y^4]$ in the correct
progression avoiding factors of $2N_b$. By inclusion-exclusion this
gives at least $Y^{4+d-o(1)}$ outputs, since each input
has $Y^{3-o(1)}$ choices and there are $Y^{1+d}$ inputs. They have
unit linear terms by (1). In any output collision $q\mid b'N_b-bN_{b'}$.
If this determinant is nonzero it costs $Y^{o(1)}$ choices per pair
by the divisor bound. If zero, reduced denominators force $b=b'$
and the exact linear terms from (1) agree. The shift aligning the
two outputs is then zero. Cancel $S$ and invert the lift through order
$j$, which forces equality of the normalized inputs, contrary to the
choice of representatives. Thus only $Y^{2+2d+o(1)}$ pairs collide.
Length and degree are at most $3Y^4$. At the new cutoff $3Y^4$ one
can retain excess exponent $d/5$. Iterate a fixed number of times
to reach order one, where normalized records are exactly the desired
unit pairs. The length of the argument makes the guaranteed exponent
very small. No numerical onset is asserted.
## 6. Finite checks

Run `python3 -B diagonals.py` from this directory.
The two rational normalizing sums are approximately $1.3636663$ and
$1.2584806$. The script realizes all 32 two-letter paths on the small
alphabet $s=2,3$, $e=0,1$ in both families combined. It checks both
series through degree three by inverting cuts on the actual words.

The script also realizes all nine ordered pairs of primes from
$\{3919,4139,4909\}$ with $Q_0=123$ and $P_0=3212445$.
Here $h=5$, $a=11$, $d_h=14$, $d_a=49$. All three primes are $14$
modulo $55$. Choose the two shared shifts $(k,i)$ according to the
desired second coordinate, respectively $(35,25),(36,26),(50,12)$.
Then $D_H(V)=399+55(k+i)$, so even the smallest first coordinate
leaves padding at least two. The resulting targets have lengths 86
through 126. The checks independently compute their preimage counts.

The optional command `python3 -B diagonals.py --audit-labels`
checks a separate result, the [uniform lower bound](typical.md).
It rebuilds a prefix witness for each generated residue, with the
alternate layout $vYvPmm$ in the donor step, taking donor $Yv$ above
the disjoint word $P$. The final check uses just the two inverse
recursions and binary and ternary cuts on the resulting words, rather
than evaluating generating functions. All 2,127 offsets passed and
the longest chosen prefix has length 487. This does not test the
subsequent CRT cover or replace the asymptotic arguments.
