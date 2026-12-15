# Adversarial check of the round-six dichotomy

This internal AI review is based on the [finite](../round6/finite.md), [cofinite](../round6/cofinite.md) and [arithmetic](../round6/arithmetic.md) drafts. External peer review is pending.

## Verdict

I found no false step in the three principal proofs as written. The most delicate points are the preservation of the leading coefficient in finite (5), the low-order numerical case in the cut bound, and the sharing of labels between the two completion chains. I give explicit independent checks below. These are written arguments. The separate [Lean development](PrimeCount.lean) now verifies the classification using a coarser numerical bound. The sharp initial segment here remains a written proof.

There is a stronger sharp conclusion for uniform words. Among positive first counts below $2^k$, a positive second count occurs exactly at $1$, $2^{k-1}$ and $3\cdot2^{k-2}$. In each case it must be one. In particular the smallest positive first count compatible with a second count greater than one is exactly $2^k$. The proof is at the end of this report.

## Finite side

1. **Terminal run, including empty slots.** A split of $Xm^a$ does not have a unique refinement to a split of $X$. This is a potential counting trap in (5). The text correctly uses total weights. I suggest making that point transparent with the full identity
   $$
   G^H_{Xm^a}=\sum_{c=1}^a
     \left(\mathbf1_{c=a}+u z^{a-c+1}\right)
     \sum_{s\ge0} C^H_{s+c}(X)u^s.
   $$
   The first slot meeting the run contains $c$ copies of $m$, after $s$ preceding slots. By (3) replacing its lower part by $c+1$ slots gives exactly the weighted sum $C_{s+c}^H(X)$. For $r\ge1$ trailing slots there are $\binom{a-c+r-1}{r-1}$ weak splits of the constant suffix. They contribute $u z^{a-c+1}$, including the case of an empty suffix. No trailing slot is also possible precisely for $c=a$. If $v=v_H(X)\ge a$, the $c=a$ term starts with $\lambda_H(X)u^{v-a}$, and every smaller $c$ starts at degree at least $v-a+2$. If $v<a$, the constant coefficient is $C_a^H(X)>0$. The lower bound $a+1$ in this branch needs $X\ne\varnothing$, as the text specifies.
2. **Repeated maximum for tortoise.** In (4) the two designated maxima must be consecutive occurrences of that label, which follows from the hypothesis on $B$. A positive piece containing both ends at the last maximum. The cut in its inverse recursion cannot be earlier than the preceding maximum, by the strict right bound, or any later, by the requirement that the left output end at a maximum. For pieces where the preceding maximum is alone on the left of the cut between pieces, there may be many trailing empty pieces. Counting just after the last nonempty left piece removes the extra factor $z$ as in (2). When $B=\varnothing$ the result multiplies the series by $z$, which retains the leading coefficient. To remove a minor ambiguity, state explicitly that $m$ is maximal in $YBm$. All uses satisfy this.
3. **Equality extraction.** In the separated case $X=YBm^b$, the exact orders are $v_H(Y)+1+(v_H(B)-b)_+$ and $v_T(Y)+v_T(B)$. If $v_H(B)\ge b$, equality also forces $b=1$, even though this consequence is left implicit. Otherwise the new prime interval lies entirely after $Y$. In the inherited terminal case $U m^a$, equality is possible only with $a=1$ and positive tortoise order on $U$. No induction stage reuses a position of an earlier interval. Labels may recur across disjoint intervals. The proof never needs label disjointness. Every selected interval has an earlier copy of its last letter immediately to its left in the containing word, useful for multiplicity-sensitive corollaries.
4. **Balance and cuts.** The canonical-block argument uses the existing overlap closure proof. The graft at a weak ascent must use the first postorder leaf, attaching the left tree as the right child for hare and the left child for tortoise. In the equality case the matching label is on the allowed side and all upper bounds at ancestors persist. For the coefficient calculation in (9), with $l=a+1$, the unsimplified coefficient is
   $$
   \binom{l+1}i+\sum_{j=1}^{l-1}\binom{j+1}i-2\binom li.
   $$
   Hockey-stick summation gives exactly $c_i$ in the text, including the correction at $i=1$. For $l=2$ one has $(c_1,c_2,c_3)=(1,2,1)$, the boundary case where the coefficient on $S$ cannot be weakened. For $r\ge2$ one uses $c_{r+1}\ge1\ge2^{2-r}$ even if $r=l$. For (10) with $r=1$, $s$ can be $-1$, but the argument needs only $s\le L-1$ and $s=d-1$. Indeed $3(L-s/2)\ge3(L+1)/2$. No positive balance is required of $Z$ in the second application.
5. **Endpoint at the prescribed multiplicity.** In the saturated case $v_H(X)=k$ it is essential that $T(W)>0$ forces $v_T(X)\le1$ before (6) is used. Then $\Omega(n)<k$ forces $v_T(X)=1$ and $\Omega(n)=k-1$. In particular $D_T(X)$ is the leading coefficient. The product step uses $(1+x+y)^2-(1+x)^2-(1+y)^2=2xy-1\ge1$ on base-two logarithms of integers at least two. The cases $n=1$ and $T=0$ in the text are valid separately.

## Cofinite side

* **Counting identity.** There are exactly $k$ internal occurrences of $v$. In a positive hare factor crossing one of those positions, its endpoint would be below $v$ or a later $v$ separated by a nonempty gap. Both alternatives are impossible. Thus no slot can be empty in the $k+1$-slot decomposition. Tortoise needs only the cut after the final $v$. In the internal block $G_A^T=z^{|P|+|R|+2+a_0}$, so the displayed second count is exact. The $k=2$ threshold gives $|R|=1$ at equality, which is allowed.
* **Selection of high letters.** Let $j$ be the number of available twos and $h=k-3$ the required sum. If $2j<h$ one needs $h-2j$ ones, at most $k-1-j$. Otherwise the only possible obstruction is odd $h$ with no ones. Putting a three first when one exists leaves at least one unit weight unless every factor is three. In that exceptional even case, $u$ occurs $2+(k-2)=k$ times and $q$ occurs $1+(k-2)=k-1$ times. The terminal $q$ in $P$ is a distinct position from the copies in the $B_i$.
* **All lengths in the tail.** In choosing $s$, minimality cannot be invoked at $s-k$ if $s-k<d+2k$. In precisely this case use $M(s)-L\le(k-1)(k+1)$ since $L\ge M(d+2k)$. Otherwise $M(s-k)<L$ gives the same required strict inequality $M(s)-L<k(k+1)$. The number of pairs is therefore at most $k$. At the extreme $s=d+2k$ and $j=k$, the starting run is still distinct and untouched. The two members of a modified pair can be placed in any order since each new root exceeds all the constant subwords.
* **The second chain.** The label $y_i=r_{i+2}$ lies in $C_{i+1}$ but its last letter is $r_{i+1}>y_i$. Thus every crossing from the left part to the right run of copies of $y_i$ ends below that last letter. The new root $r_i$ exceeds both parts. The accounting for each $y_i$ is $1+1+(k-2)=k$, also when $k=3$. The three auxiliary runs of $C$ use distinct fresh labels. The required ordering has no cycle. Choosing labels by ranks after the construction avoids needing unused integers in any given gap.

## Arithmetic side

The threshold estimate is valid including the extra exceptional block of length $2k$. For $k\ge3$, $(k+2)2^k\ge(k+2)(2k+2)>2k^2+5k+2$. In the equality family the prefix has the minimum hare factors $4$, $k-1$ copies of $234$, and $2\,1^k\,3$. Its tortoise order is exactly one because it ends below $4$ and the cut after the last $4$ has positive weight. This proves the equality claim.

For the differential argument, divide a common factor of $1-y$ from the annihilator only after passing to $B_k$. Its coefficients in $x$ are polynomials in $y$, so specialization commutes with the operator. At fixed shift the falling factorials have different degrees, ruling out a vacuous recurrence. The CRT runs can be made arbitrarily long and arbitrarily late. The argument for the complementary sequence handles a nonzero last polynomial beyond its finitely many roots. For the finite-field argument, $v$ need only be a nonempty digit string. Appending it acts by $z\mapsto q^{|v|}z+[v]_q$, invertible modulo $N$ even if $[v]_q=0$. The pumped string is still canonical because $u$ is nonempty. These steps pass conditional on the cited automata theorem.

Two useful clarifications are available. First, the final statement about $k=1$ is specific to uniform words. It fails for the larger class defined by the multiplicity of the maximum alone, as $2123$ has $(H,T)=(2,4)$. Second, the zero row equals all nonnegative integers if the individual tortoise spectrum theorem in the uniform-word manuscript is invoked. Cofiniteness as stated needs no external spectrum theorem.

## A sharper exact initial segment

**Proposition.** For each $k\ge2$ and $1\le n<2^k$, the set of positive elements of $J_k(n)$ is $\{1\}$ for
$$
 n\in\{1,2^{k-1},3\cdot2^{k-2}\}
$$
and empty otherwise. In particular the first positive row containing any $t>1$ is $2^k$, by the cofinite theorem. The first nonunit positive row containing any positive $t$ is $2^{k-1}$.

**Proof.** The constant word gives $n=t=1$, and the preceding finite proof handles the entire unit row. Suppose $1<n<2^k$ and $T(W)>0$. Write $W=Xm^k$ with $X$ nonempty and $k$-uniform. If $X$ has one label then $H(W)=\binom{2k}k\ge2^k$, a contradiction. Otherwise $|X|\ge2k$.

Suppose first $v_H(X)<k$, and let $r=v_H(X)+1\le k$. In the notation of finite (9), every $N_i(X)$ with $r\le i\le |X|$ is positive. Start with the canonical split, and while a factor has length greater than one, split it into two positive factors. This is possible since (9) gives $b(U)>0$ for $|U|>1$, using $R(U)\ge(|U|-1)/2$. For $r\le(k+1)/2$ the upper half of the binomial sum therefore gives
$$
 H(W)\ge\sum_{i=r}^{k+1}\binom{k+1}i\ge2^k.
$$
For $r>(k+1)/2$, $s=\delta(W)+r-2\ge r-2$ by tortoise positivity. Thus
$$
 H(W)\ge2^{r-2}\binom{k+1}q,\qquad q=k+1-r.
$$
Here $1\le q<(k+1)/2$. For $q\ge2$ one has $\binom{k+1}q\ge\binom{2q+1}q\ge2^{q+1}$ by induction starting at $\binom52=10$. The last binomial grows by a factor $(2q+3)(2q+2)/((q+2)(q+1))>2$ per step. For $q=1$ and $k\ge3$ the same bound holds since $k+1\ge4$. These cases all give $H(W)\ge2^k$. The only exception in the estimate is $k=2,r=2$, where $H(W)=3N_2+N_3\ge4$ by the positive refinement above. Thus the entire unsaturated case is impossible.

It follows that $v_H(X)=k$. Since $n<2^k$, $\Omega(n)\le k-1$. Equality in finite (6) now gives exactly $k-1$ primes in (7), with product below $2^k$. These are either all twos or one three and all remaining twos. Indeed replacing one two by a prime at least five or replacing two twos by threes already multiplies $2^{k-1}$ by more than two.

For each extracted prime $p=C_b^H(B)\le3$, $B$ is nonempty and $T(B)>0$. Since $p\ge b+1$, either $b=1$ or $b=2$. For $b=1$, $H(B)>0$ and $p\ge2H(B)$, so $H(B)=1$ and $T(B)=1$. For $b=2$, if there is one positive block the same conclusion follows from $3H(B)\le p$. If there are two, $3N_2+N_3\le3$ forces $N_3=0$. Refinement forces both blocks to be singletons. Their boundary descends, contradicting $T(B)>0$. Hence the product of the second counts in (7) is one.

Sharpness follows from the words
$$
 (2\,1)^k\,3^k,\qquad
 3\,1\,1\,3\,(1\,3)^{k-2}\,2^k\,4^k .
$$
In the first prefix the $k$ copies of $2$ force the hare factors $2$, then $k-1$ copies of $12$, then $1$. In the second prefix the $k$ copies of $3$ force the factors $3$, then $113$, then $k-2$ copies of $13$, then $2^k$. The factor $113$ has hare count three. Each tortoise gap is constant, and the terminal cut is forced, giving one in both cases. Both words are $k$-uniform, including $k=2$. This proves the proposition.

By the [formal zero-column theorem](Axes.lean), zero belongs to every row. Given a uniform target of hare count $n$, prepend $k$ fresh decreasing constant runs of length $k$ all above its labels, and append $k$ copies of a fresh maximum. The $k$ boundaries in the prefix are forced for both maps. Hare retains $n$ and tortoise has insufficient slots. This upgrades the proposition to an exact description including zero.

The uniformity hypothesis is essential for this sharpening. The word $1\,2^k$ has counts $(k+1,2)$ with only the largest multiplicity prescribed.

## Independent finite checks

[The replay](initial.py) uses a separate Python interval recursion with the literal binary splits at the first and last maximum, excluding equal maxima on the left or right as appropriate. Both sharpness examples gave the displayed values at every $2\le k\le30$. It also enumerates rank-normalized $k$-uniform targets with terminal maximum run $k$, total length at most 12, for every $2\le k\le12$. Other targets have zero hare count. The numbers checked by $k$ were $116018,1702,72,2,2,1,1,1,1,1,1$. No target violated the initial-segment description. These finite checks do not replace its proof.
