# Simultaneous modular prescription for the two stack-sorting maps

Research draft for Rudik Rompich. OpenAI Codex developed the argument and checks. The proof is for independent review. See [the witness program](universal.py) and [its transcript](universal.txt).

## The result

Use the hare and tortoise maps of [Defant and Kravitz](https://arxiv.org/abs/1809.09158). For $F=H,T$ let $F(W)$ count the inputs with output $W$ and set $F(\varnothing)=1$. Write
$$
 G^F_W(u)=\sum_{j\ge0}C_j^F(W)u^j,\qquad
 C_j^F(W)=\sum_{W=W_0\cdots W_j}\ \prod_{i=0}^j F(W_i),
$$
where any of the consecutive pieces can be empty. The constant term is the fertility. A jet of order $k$ means the coefficients through $u^k$.

**Theorem.** Fix any integers $m\ge2$ and $k\ge0$. For **every sufficiently large** $N$, the map
$$
 W\longmapsto\big(G_W^H,G_W^T\big)\pmod{m,u^{k+1}}
$$
from words with exactly two copies of each of $1,\ldots,N$ is onto the square of $(\mathbb Z/m\mathbb Z)[u]/(u^{k+1})$. One can require both fertilities to be strictly positive as integers. This includes zero residues and arbitrary nonunit constant terms.

This result concerns finite modular data. It does not realize arbitrary pairs of exact integer fertilities. In particular the modulus cannot be replaced by an equality in the prime diagonal problem. The degree-five obstruction for the [standard branch family](branch-image.md) does not survive arbitrary word constructions.

For a concrete example, the following word on 15 labels escapes the standard family's obstruction.
$$
 (14,8,12,6,3,2,3,1,1,4,4,5,7,7,13,14,11,11,5,2,6,8,9,9,10,10,12,13,15,15).
$$
The fertilities are $(2190201,7824)$ in hare and tortoise order. The weak hare coefficients through degree five are
$$
 (2190201,25394150,175952100,934323650,4173441925,16443644351)
 \equiv(1,0,0,0,0,1)\pmod{25}.
$$
The check uses the inverse recurrence directly. See also the [extension to every uniformity and all stack capacities](uniform.md).

## 1. Operations

Use $z=(1-u)^{-1}$ and write $\partial F=(F-F(0))/u$ for the backward shift, not the derivative. A fresh maximum appended to a word acts in both channels by
$$
 L(F)=z\partial F.
$$
A separated join $ABv$ of nonempty words with disjoint alphabets, all letters of $A$ above $B$, and $v$ a fresh maximum, multiplies both series. See the [cut identities](../publications/prime-rows/main.tex). For completeness, no positive piece crosses the boundary in $AB$ since it would end below a maximum. Cutting after the final nonempty left piece gives $G_{AB}=uG_A G_B/z$. For a fresh maximum, remove it from the last nonempty piece. Its two preimage slots split the old piece in every possible way, giving the extra cut in $\partial$, and trailing empty pieces give the factor $z$. These two formulas give the join. Both operations preserve positive integer fertilities when applied to positive inputs. They preserve multiplicities of at most two, the condition on our intermediate words.

A singleton has series $z^2$ in both channels and an equal pair has $z^3$. Thus for any $n=2a+3b\ge2$, a separated product of $a$ singletons and $b$ pairs has both series $z^n$. Call it a tight word. Define the weight $w=|W|+1$ and let $d$ count its doubled letters. Under joins both statistics add, while appending a fresh maximum adds one to the weight. Our tight word has $(w,d)=(n,b)$, with $b\equiv n\bmod2$.

Work now at any finite precision $K$ modulo $m$. Put
$$
 P_m(K)=m\prod_{p\mid m}p^{\lfloor\log_p\max(1,K)\rfloor}.
$$
If $P_m(K)\mid n$, then $\binom ni\equiv0\bmod m$ for $1\le i\le K$, using $i\binom ni=n\binom{n-1}{i-1}$ prime by prime. Thus $z^n=1$ to this precision. We may realize **any** integral power of $z$, even a negative one, by a positive exponent at least two. Given an even auxiliary modulus $D$, we may simultaneously preserve the requested exponent modulo $D$ as a weight, by adding multiples of $\operatorname{lcm}(P_m(K),D)$. The doubled-letter count of this padding then agrees with the requested exponent modulo two. Every application of $L$ needs one more input coefficient than output coefficients. Throughout, compute the required precision backwards before replacing powers by tight words.

## 2. A shift that produces all diagonal jets

The operation
$$
 S(F)=z^{-2}L(zF)=F(0)+\partial F
$$
is realized to any finite precision by the preceding operations. It preserves weight modulo $D$ and toggles the parity of $d$. Its $t$-fold iterate has constant coefficient $\sum_{i=0}^t [u^i]F$ and positive-index coefficients $[u^i]S^t(F)=[u^{t+i}]F$.

Fix $j\ge1$ and a desired output precision $K$. Choose an even $n>j$ divisible by both $D$ and $P_m(j-1)$. Start with $z^{-n}=(1-u)^n$ to precision $K+n-j$. Then
$$
 S^{n-j}(z^{-n})\equiv -1+u^j\pmod{m,u^{K+1}}.
$$
Indeed the last coefficient of the binomial is one, the preceding $j-1$ coefficients vanish modulo $m$ by symmetry, and the sum of all coefficients is zero. This output has weight zero modulo $D$ and $d\equiv j\bmod 2$. At $j=1$, multiply by $z$ to get the constant $-1$ with weight one and even $d$. Multiplying by this constant supplies
$$
 1-u^j,\qquad w\equiv1\bmod D,\qquad d\equiv j\bmod2.                 \tag{1}
$$

Every jet with constant one is a product of these factors. Match successive coefficients in increasing order, since multiplying by $(1-u^j)^e$ subtracts $e$ from coefficient $j$ and preserves all earlier ones. Choose $0\le e<m$. The empty product may be represented by tight padding of exponent zero modulo the period. Finally an arbitrary target $Q$ is $L(1+u(1-u)Q)$, using the unit-constant construction one order higher. We have therefore realized $(Q,Q)$ for any jet $Q$.

**Independent length adjustment.** In (1), either $j=K+1$ or $K+2$ supplies the identity jet. Both add one to the weight and their changes in double-count parity differ. In fact **at most two** blocks suffice. In the $j=1$ sign factor there is no internal binomial coefficient to kill, so its starting even exponent $n'$ can be any even integer at least two. The weight of the block is then $1-n-n'$ modulo $D$ and its parity change in $d$ is still $j\bmod 2$. We may also drop $D\mid n$, retaining even $n>j$ divisible by $P_m(j-1)$. Every odd weight is available by choosing $2\le n'\le D$, and two odd weights give any even weight. Choose $j$ of the required parity in the last block.

## 3. Separating the two channels

For $122$ the first three coefficients of the two series are $(3,9,19)$ and $(2,7,16)$. They follow directly from cutting the three positions, or from the inverse recursions. Join this word with a diagonal realization of $1+4u^2$ and append a fresh maximum. Write $\mathbf W$ for the resulting pair of series, regarded as a column, and $\mathbf W_0,\mathbf W_1$ for its first two coefficient columns. Then
$$
 \mathbf W_0=\binom97,\qquad \mathbf W_1=\binom{40}{31},
 \qquad 9\cdot31-7\cdot40=-1.
$$
In particular the two columns $\mathbf W,\partial\mathbf W$ form a basis over every truncated residue ring. Use the construction above to as high a precision as needed.

Given a pair $\mathbf Q$ through order $k$, set $\mathbf B=\mathbf W_1+u(1-u)\mathbf Q$ through order $k+1$. Solve
$$
 \mathbf W A+(\partial\mathbf W) C=\mathbf B/z .
$$
The determinant is a unit by its constant term. At zero $A(0)=0$ and $C(0)=1$, so $C$ is a unit even for composite $m$. Realize diagonal words for the scalar jets $C$ and $1+uA/C$. Join the second to $\mathbf W$, lift, then join the first. The result is
$$
 C L\big(\mathbf W(1+uA/C)\big)
 =z\big((\partial\mathbf W) C+\mathbf W A\big)=\mathbf B.
$$
One last lift gives exactly $\mathbf Q$ through order $k$. For clarity, $\mathbf W$ and $1+uA/C$ are needed through $k+2$ and $C$ through $k+1$. This proves simultaneous prescription on words of multiplicity at most two.

## 4. Completing the word

Let $U$ be such a word with an odd number $s$ of singletons, and let $C$ now denote a tight permutation on precisely its singleton labels, with both series $z^{s+1}$. This exists by joining $(s+1)/2$ singletons, using the other $(s-1)/2$ letters for internal maxima and assigning the labels in order. Take fresh maxima $x<y$ above $U$. The word
$$
 V=xUxCyy
$$
has every label exactly twice. With $K_0=1+u^2z$ its series are
$$
 G^H_V=zK_0 L(G_U^H)\,z^{s+1},\qquad G^T_V=z^3G_U^T\,z^{s+1}.       \tag{2}
$$

To verify the first identity set $X=uz=z-1$. For a nonempty word let $P(X)$ be the generating polynomial in which the weight of a cut into $i$ nonempty pieces multiplies $X^{i-1}$. Inserting empty pieces gives $G=z^2P$. The boundaries in $x\mid Ux\mid C$ force cuts in any positive hare factorization. A piece starting at the first $x$ and continuing past it ends below its maximum or contains separated maxima. A piece crossing into $C$ ends below $x$. Thus the prefix polynomial is $X^2 P_{Ux}P_C$. Appending two fresh maxima multiplies this polynomial by $z^3/X^2+z^2$. Indeed maxima in the same piece offer three slots, contributing $\sum_{i=0}^3\binom3iX^{1-i}$, and maxima apart give two slots and a singleton, contributing $\sum_{i=0}^2\binom2i X^{2-i}$. There are at least three pieces in every prefix partition. Substitution gives $z+X^2=zK_0$ as the multiplier on $G_{Ux}G_C$.

For tortoise the repeated maximum identity $G^T_{AvBv}=G^T_{Av}G^T_B$ gives $G^T_{xUx}=z^2G^T_U$ and appending a second $y$ multiplies by $z$ since $G_\varnothing=z$. The boundary just before $C$ forces a cut, so the first $y$ gives a product. This yields (2). The constant terms of (2) are positive integers for the constructed inputs.

## 5. Every sufficiently large alphabet

Choose $P=\operatorname{lcm}(4,P_m(k+1))$, and put $D=2P$. To target $\mathbf Q=(Q_H,Q_T)$ use Section 3 through order $k+1$ to make a word $U_0$ with jets
$$
 G^H_{U_0}=1+u(1-u)Q_H/(zK_0),\qquad G^T_{U_0}=Q_T/z^3.
$$
Extend the second jet arbitrarily if needed. For each residue of the desired alphabet size $N$ modulo $P$, apply the independent adjustment at order $k+1$ to arrange
$$
 |U_0|\equiv 2N-3\pmod{2P},\qquad s_0=|U_0|-2d_0\equiv3\pmod4 .
$$
The first restriction makes the length odd, so the second is achieved by choosing $d_0$ modulo two. Define $N_0=(|U_0|+s_0+4)/2$. Then
$$
 N_0-N\equiv(s_0+1)/2\pmod P.
$$
Choose $0\le b<P$ congruent to $N_0-N$ modulo $P$, so $b$ is even. For $N\ge N_0+2P$, let $t=N-N_0+b$. This is a multiple of $P$ and $t\ge3b$, hence $t=2a+3b$ with $a\ge0$. Join $U_0$ with the tight word of weight $t$ having $b$ doubled letters. It leaves the jets through order $k+1$ unchanged. The new singleton count is $s=s_0+t-2b$, so $s+1\equiv0\bmod P$. The completed word in (2) has exactly $N_0+t-b=N$ distinct labels, and the final factor $z^{s+1}$ disappears at the requested precision.

There are finitely many target pairs and residue classes of $N$ for fixed $m,k$. Taking the maximum of $N_0+2P$ over them proves the theorem. All operations use only order comparisons, so relabeling increasingly gives precisely the requested alphabet.

## 6. Quantitative consequences

Write $\omega=\omega(m)$ for the number of distinct prime factors. The construction works for every
$$
 N\ge C_m(k+1)^{1+\omega+\omega^2}.
$$
Indeed $P_m(K)=O_m((1+K)^\omega)$. All requested precisions before constructing the individual factors are at most $k+O(1)$. The even exponents in Section 2 can be chosen $O_m((1+k)^\omega)$ by taking the next admissible multiple, including during length adjustment. This also bounds the precision anywhere inside a shift chain. Each tight pad therefore costs $O_m((1+k)^{\omega^2})$ positions, since the periods are nested under divisibility and the auxiliary weight modulus only needs an extra bounded power of two. Each factor uses $O_m((1+k)^\omega)$ pads. Each diagonal jet uses at most $(m-1)(k+O(1))$ factors, the number of diagonal jets is bounded, and the two adjustment blocks satisfy the same estimate. This proves the bound, in particular a cubic threshold at prime powers. It can substantially overestimate small witnesses.

There are also many witnesses at each large length. For fixed $m,k$ and any target pair, the number of words in the fiber lies between $(N!)^2/C_{m,k}^N$ and $(2N)!/2^N$ for some constant $C_{m,k}$. Thus the logarithm is $2N\log N+O_{m,k}(N)$.

To see the lower bound, it suffices for the join rule that the **last** letter of the left child exceed all right labels. On $s=2l-1$ distinct labels choose a tight permutation by splitting its $l$ leaves into $\lfloor l/2\rfloor$ and $\lceil l/2\rceil$. Reserve the largest label for the root and the second largest for the left root. For child sizes $a,b$, the other left labels may be chosen in $\binom{s-2}{a-1}$ ways. Consequently the number $f(s)$ of constructions has
$$
 f(s)/s!\ \ge\ \frac{1}{s(s-1)}\,\frac{f(a)}{a!}\,\frac{f(b)}{b!}.
$$
They yield distinct words since the split positions are fixed. The log loss is $O(s)$, by summing at most $2^i$ costs $2\log(2\lceil l/2^i\rceil)$ at depths $0\le i<\lceil\log_2 l\rceil$ and using $\sum_{j\ge1}j/2^j<\infty$. Thus $f(s)\ge s!/C^s$.

In Section 5 both the tight padding's singleton-leaf part (weight $2a$) and the final permutation on $s$ labels have $N-O_{m,k}(1)$ positions. If $b>0$, place its pair leaves in a separate tight subtree joined to the first part. Choose fixed label sets and vary the two large permutations independently. The singleton label set is unchanged, and the two varying segments can be read back separately. The resulting lower bound absorbs the bounded size offsets in the exponential factor.

## 7. Reproduction

Run **python3 -EB universal.py | diff -u universal.txt -** beside this note. The program checks the small example, primitive operations and completion by interval recurrences. Larger witnesses are represented as plans and their residues evaluated from the composition rules. To construct your own, use **build(m, h, t, N)** with tuples in ascending degree. If the requested length falls below the construction threshold the result may use a larger alphabet in the same residue class. Read **plan.doubles** for its actual alphabet size and **plan.materialize()** to expand short plans.
