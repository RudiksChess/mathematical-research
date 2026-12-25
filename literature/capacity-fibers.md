# Intermediate stack capacity is not determined by the endpoint fertilities

**Research note for Rudik Rompich · 19 December 2026 · draft for independent review**

The [follow-up proof](middle-classification.md) gives a finite criterion at every fixed positive hare count above one, and the [small spectra](middle-small.md) include the exact cases at six and nine.

[Khan, Definition 2.1](https://arxiv.org/pdf/2609.05681#page=2) defines $s_m$ by pushing a smaller letter, popping a smaller top before retrying a larger input, and allowing at most $m$ equal letters together on the stack. At capacity, pop one equal top and retry the input. Write $F_m(w)=|s_m^{-1}(w)|$. On words with three copies of each letter the [Defant–Kravitz](https://arxiv.org/abs/1809.09158) tortoise and hare counts are $F_1$ and $F_3$, respectively. The multiset is preserved on a pass.

**Proposition.** For every $r\ge1$ there is a positive integer $h_r$ and a family of 3-uniform words on $4r-1$ letters for which
$$
 F_1(w)=1,\qquad F_3(w)=h_r,\qquad
 \#\{F_2(w):w\text{ in the family}\}\ge r+1.
$$
In fact all cut counts at both endpoints agree throughout the family. One may take $18^r\le h_r\le4^{12r-3}$. Thus the number of possible positive middle fertilities is unbounded, and at least a constant times $\log h_r$ along this sequence.

## 1. A finite pair

Let $P_m(w)_j$ be the sum of products of $F_m$ over decompositions of $w$ into $j$ consecutive **nonempty** pieces, $1\le j\le |w|$. Take
$$
 A=221121333,\qquad B=212211333.
$$
Their entire records are as follows, beginning at $j=1$.

| Capacity | Word | $P_m$ |
|---|---|---|
| 1 | both | 1, 8, 28, 56, 70, 56, 28, 8, 1 |
| 2 | $A$ | 3, 18, 49, 80, 86, 62, 29, 8, 1 |
| 2 | $B$ | 7, 29, 63, 91, 91, 63, 29, 8, 1 |
| 3 | both | 18, 49, 83, 101, 93, 63, 29, 8, 1 |

A reproducible finite proof is in [check_frontiers.py](check_frontiers.py). For each substring, generate every distinct rearrangement and count those producing it by the forward stack rule. For each of the $2^8$ cut masks multiply the counts of its pieces and add to the appropriate coordinate. The computation uses no inverse identities. The script also compares both endpoints with independent first- and last-maximum recursions on all $9!/(3!)^3=1680$ inputs.

## 2. A join that preserves the comparison

Relabel two nonempty 3-uniform words $U,V$ on disjoint alphabets with every letter of $U$ greater than every letter of $V$. Put
$$
 J(U,V)=UVxxx
$$
where $x$ is a fresh largest letter. This is again 3-uniform.

For any capacity, a nonempty output ends in a largest letter, because a copy of the largest input remains on the stack until the drain. No positive piece can cross $U|V$ in $UV$. Hence $P_m(UV)$ is the ordinary convolution of the two records with indices added.

For $R$ below $x$ and $1\le i\le3$, put $c=\min(i,m)$. The fertility of $Rx^i$ is the sum of products of $F_m$ over splits of $R$ into $c+1$ consecutive pieces allowing empties, with $F_m(\varnothing)=1$. Indeed, the first $c$ copies of $x$ separate independent input blocks. When $i>m$, reading the next copy emits the first $x$. Subsequent interstitial blocks and the final block must be empty or a smaller symbol would follow an emitted maximum. This describes all inputs uniquely, also when $i\le m$ and the first $x$ is emitted during the drain.

Here is the resulting transform for **all** nonempty cut counts of $Wx^3$ with $W$ nonempty. For $a,b\ge0$ write $c(a,b)$ for the number of compositions of $a$ into $b$ positive parts, taking $c(0,0)=1$ and $c(a,0)=0$ for $a>0$. Extend the record by zero outside $1,\ldots,|W|$. Then
$$
 P_m(Wx^3)_j=
 \sum_{s=0}^{j-1}\sum_{i=1}^3 c(3-i,j-1-s)
 \sum_{\ell=0}^{\min(i,m)+1}
 \binom{\min(i,m)+1}{\ell}P_m(W)_{s+\ell}. \tag{1}
$$
There are $s$ pieces before the first piece containing $x$, which contains $i$ copies. Its earlier letters occupy $\ell$ nonempty slots among $\min(i,m)+1$ slots. The remaining $3-i$ maxima occupy the final $j-1-s$ pieces. Those pieces are constant and have fertility one. This proves (1).

Both operations have nonnegative coefficients. In particular, equality of a record survives the join, as does coordinatewise domination. For $m=2$ strict increase in the first coordinate of one child gives strict increase in the first coordinate of the join whenever the other child has positive fertility. Indeed $P_2(UV)_2=F_2(U)F_2(V)$ enters (1) at $j=1,i=3$ with coefficient $\binom32=3$. At $m=1$ the join has fertility exactly $F_1(U)F_1(V)$. At $m=3$ the fertility is at least $\binom42F_3(U)F_3(V)$.

## 3. Amplification

Fix a full ordered binary tree with $r$ leaves, each initially $A$, and use the join at every internal vertex. Use the same tree and alphabet order throughout. Replace leaves by $B$ one at a time. The table and (1) show that all $r+1$ endpoint records agree at each respective endpoint, while the $r+1$ middle fertilities strictly increase. There are $3r+(r-1)=4r-1$ letters. The lower bound for $h_r$ follows by multiplication. A hare preimage of a fixed length-$n$ word determines a binary tree shape by splitting at the first maximum. The output determines the labels by postorder, and reading inorder recovers the input. Thus at most the $n$th Catalan number of inputs are possible, giving $h_r\le4^{12r-3}$. $\square$

**Small examples.** For two leaves the common hare count is 14,389 and the middle counts on the chain are 135, 276 and 553. For three leaves, joining from the left, the common hare count is 13,592,453 and the chain gives 6,984, 13,611, 26,001 and 53,480. These larger examples use formula (1). The script also compares (1) with direct forward enumeration on the join $222111333$.

**Next question.** Can the same endpoint fiber contain at least $h^\epsilon$ middle counts for infinitely many $h$ and some fixed $\epsilon>0$? The proof gives one chain in a Boolean cube. Many different placements of the same number of replacements might coincide. To test exponential growth, compare full middle records and middle fertilities separately, using asymmetric trees to reduce symmetry. Counting all $2^r$ choices as distinct would be unjustified.

**Scope and provenance.** Proposed during an AI-assisted literature review. The proof is elementary with a finite table checked by code. It establishes no prime-row assertion. Priority has not been established. Check [He’s indexed structural abstract](https://api.openalex.org/works/W7241597767) as well as Khan before preparing a public manuscript.
