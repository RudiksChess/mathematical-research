# Exact modular weak-cut coefficients for permutations

Research draft for Rudik Rompich, developed by OpenAI Codex. This is a written proof candidate for single-occurrence words, pending independent review. The [test script](permutation_jets.py) and [transcript](permutation_jets.txt) check examples and finite identities.

The [linear threshold argument](permutation-linear.md) strengthens the eventual result below and uses only the bounded-degree case of [the quadratic argument](permutation-quadratic.md).

## A parity criterion in every modulus

For a nonempty permutation $W$, let $G_W(u)=\sum c_i u^i$ be its weak-cut series. Here $c_i$ counts ordered decompositions into $i+1$ possibly empty pieces, weighted by the product of their stack-sorting preimage counts. The empty piece has count one. On permutations the hare and tortoise maps coincide. Call $W$ positive if $c_0>0$ over the integers. Fix $k\ge0$ and $m\ge2$. A jet is the list through degree $k$, represented by an element of $(\mathbb Z/m\mathbb Z)[u]/(u^{k+1})$.

**Theorem.** For each sufficiently large length $N$, the jets of positive permutations of that length are as follows.

* If $m$ is odd, all jets occur.
* If $m$ is even and $N$ is odd, the odd-indexed coefficients must vanish modulo two. This suffices.
* If $m$ and $N$ are both even, $c_0$ must vanish modulo two and $c_{2j-1}=c_{2j}\bmod2$ whenever $1\le j$ and $2j\le k$. This suffices. A final odd-indexed coefficient with no partner is unrestricted.

The necessary conditions hold for permutations of every length. In the even-modulus case, the respective sizes of the two eventual images are
$$
 (m/2)^{k+1} 2^{\lfloor k/2\rfloor+1},\qquad
 (m/2)^{k+1} 2^{\lceil k/2\rceil}.
$$
Their intersection consists of the jets even in every coefficient. For instance, when $m=4$ and $k=4$ the two sets have sizes 256 and 128. The threshold length may depend on both $m$ and $k$. No claim about small lengths is made.

## 1. Necessity and construction rules

Write $z=(1-u)^{-1}$. If $p_j$ counts weighted decompositions into $j$ nonempty pieces, then
$$
 G_W=z^2\sum_{j\ge1} p_j (uz)^{j-1}.
$$
Indeed the $j$ pieces can be placed in $i+1$ slots in $\binom{i+1}{j}$ ways.

The count of a nonempty target permutation of even length is even. A preimage splits at its maximum into left and right preimages for a target split just before the terminal maximum. Recursing gives an ordered binary tree with the target as postorder, in which each label is greater than all labels below it. Conversely the inorder reading reconstructs the preimage. In a tree of even size there is a unary vertex, since a tree with only zero or two children has odd size. Switching the lone child at the first unary vertex in postorder is a fixed-point-free involution preserving the postorder. Thus modulo two only partitions into odd-sized pieces contribute, so $p_j$ vanishes unless $j\equiv N\pmod2$. Since $z^2=1/(1-u^2)$ modulo two, this gives the two asserted forms
$$
 \phi(u^2)\quad\text{and}\quad uz\psi(u^2).
$$
In the latter form $uz=u(1+u)/(1-u^2)$, giving the paired coefficients. These forms are interpreted through degree $k$.

For sufficiency we only need the following positive constructions. Keep the weight $w(W)=|W|+1$.

* A singleton has series $z^2$ and weight two.
* Putting the higher of two disjoint alphabets first and appending a fresh maximum multiplies their series and adds their weights.
* Appending a fresh maximum alone sends $F$ to $L(F)=z(F-F(0))/u$ and increases weight by one.

For the product rule no positive piece can cross the descent between the two alphabets before appending the maximum. Thus the concatenation has zero constant and series $uFG/z$ by the nonempty formula, and the last operation gives $FG$. For the last operation, if the new maximum sits in slot $j+1$ of a weak cut into $i+1$ slots, the later slots are empty. Splitting at that maximum replaces its slot by two ordered slots, so the contribution is $c_{j+1}$ of the old word. Summing from $j=0$ through $i$ proves the formula. These operations preserve positivity.

All identities below concern arbitrary **finite precision**. One application of $L$ needs one extra degree at its input. More generally, for a fixed finite expression work from the root down, requesting one further degree at every unary node. Multiplication and inversion of units preserve precision. Units of a finite jet ring have finite order, so any inverse needed as an attainable factor can be obtained by positive repetitions. To negate weight modulo a prescribed integer as well, take the number of repetitions congruent to $-1$ modulo both the element's order and the weight modulus. The weights of odd-length permutations are even. A product of such permutations still has odd length.

## 2. The characteristic-two starting point

Let $v=u^2$, $Z=(1-v)^{-1}=z^2$ in characteristic two. All powers of $Z$ are attainable at finite precision. Define $T(F)=z^{-2}L(F)$. The inverse power uses singleton products. In characteristic two,
$$
 T^2(\phi(v))=(1-v)\frac{\phi(v)-\phi(0)}v,
$$
because the first $T$ produces a series of zero constant. Thus within odd-length permutations we can implement
$$
 S_v(\phi)=T^2(Z\phi)=\phi(0)+\frac{\phi-\phi(0)}v .
$$
Choose a power of two $n>j\ge1$. Starting from $Z^{-n}=1+v^n$ and applying $S_v$ exactly $n-j$ times gives $1+v^j$. Products realize every $\phi(v)$ of constant one to any finite precision by correcting one coefficient at a time in ascending degree.

We may also prescribe any even weight modulo any power of two. To see this, at arbitrary precision the integer identity
$$
 z^{-2} L^2(z^{-2})=-1
$$
follows from $L((1-u)^2)=-1-z$. Both inverse powers of $z^2$ can be realized with weight $-2$ modulo the weight modulus. Thus the identity in characteristic two has a representative of weight $-2$, permitting all even weight changes.

## 3. Removing all higher 2-adic restrictions

For $a\ge1$ let $K_a$ consist of the series $h\in\mathbb F_2[[u]]$ for which
$$
 1+2^a h \pmod{2^{a+1}}
$$
is attainable by odd-length permutations through each finite degree. Let $K_a^0$ require in addition weight zero modulo any prescribed power of two. The witnesses may depend on the chosen precisions. Both sets are vector spaces over $\mathbb F_2$, by multiplication of near-identity factors.

Write $D(F)=(F-F(0))/u$, and let $h_1=[u]h$. **For every $h\in K_a$ and every $B\in\mathbb F_2[[v]]$,**
$$
 (D^2 h+h_1)B\in K_a^0. \tag{1}
$$
First take $B$ of constant one. Choose an odd-length permutation with series $F$ reducing to $1+v/B$ modulo two through sufficiently high degree, using Section 2. Take a witness $P$ of $1+2^a h$. The integer identity
$$
 L^2(F)=z^2(D^2F+[u]F)
$$
shows $L^2(F)$ is a unit modulo two. The ratio
$$
 \frac{L^2(FP)}{L^2(F)P}
$$
is attainable and has weight zero modulo the prescribed power, since numerator and denominator are built with identical total weight. Modulo $2^{a+1}$ its value is $1+2^a(D^2 h+h_1)B$. Indeed modulo two, $D^2((1+v/B)h)=D^2h+h/B$ and the coefficient of $u$ in this product is $h_1$. The division by $P$ removes the summand $h$. This proves (1) for units $B$. A nonunit $B$ is the sum of $1$ and $1+B$, extending (1) by linearity.

At the first step direct polynomial expansion gives
$$
 z^{-8}L^4(z^4)\equiv1+2(u^2+u^4),\qquad
 z^{-6}L(z^2 L(z^2))\equiv1+2(u^3+u^4)\pmod4.
$$
For example the two numerators before normalization, in the same order, are
$$
 48z^2+48z^3+34z^4+20z^5+10z^6+4z^7+z^8,
 \qquad 2z^2+2z^3+2z^4+2z^5+z^6.
$$
Thus (1) yields $(1+v)B$ and $(u+v)B$ in $K_1^0$ for all $B$. These span all series since $1+v$ is a unit in $\mathbb F_2[[v]]$.

Squaring $1+2h$ gives $1+4(h+h^2)\bmod8$. Every series $g$ of zero constant has the form $h+h^2$ by taking $h=\sum_{j\ge0}g^{2^j}$, a finite sum at every precision. Thus $K_2^0$ contains all such $g$. Applying (1) to $h=u^2$ supplies the missing constant. For $a\ge2$, squaring $1+2^a h$ gives $1+2^{a+1}h\bmod 2^{a+2}$. It follows that all $K_a^0$ are the full space.

Consequently an arbitrary jet with odd constant and reduction $\phi(v)$ is attainable modulo $2^e$, with arbitrary even weight modulo a fixed power of two. Start with Section 2 and correct the ratio of the target to the current unit one binary digit at a time, preserving the weight.

## 4. The odd part and mixed moduli

Let $m=2^e d$ with $d$ odd. We aim first to construct any target $F$ with $F(0)=1$ in the jet ring, of reduction $\phi(v)$ if $e>0$, with arbitrary even weight modulo any given even $M=2^a D_0$ where $D_0$ is odd. All uses of the Chinese remainder theorem below concern finitely many coefficients and weights.

**Construction on the odd side.** Fix $d>1$. Products of singletons realize any power $z^b$ modulo $d$ with weight $b\bmod D_0$. Indeed $z$ has odd order in every finite jet ring modulo $d$. The group $1+u(\mathbb Z/d\mathbb Z)[u]/(u^{k+1})$ has order $d^k$. Choose a positive even exponent congruent to $b$ modulo this order and $D_0$. Then
$$
 S_u(F)=z^{-2}L(zF)=F(0)+D(F)
$$
preserves weight modulo $D_0$. For any $j\ge1$, choose $n>j$ with $n\equiv j\bmod2$ divisible by $dD_0$ times the odd part of $\operatorname{lcm}(1,\ldots,j-1)$ (empty lcm one). For $1\le i<j$, we have $d\mid\binom ni$ by $i\binom ni=n\binom{n-1}{i-1}$, considering each prime power of $d$. Applying $S_u^{n-j}$ to $z^{-n}=(1-u)^n$ gives
$$
 (-1)^n(u^j-1)\pmod d.
$$
The retained middle coefficients vanish and the new constant is minus the sum of the retained positive-degree coefficients. If needed multiply by the exact sign factor from Section 2. Thus $1-u^j$ is attainable. Products of its powers successively set all coefficients of a target of constant one. Taking an even $j$ beyond the requested precision produces an identity of weight $-2\bmod D_0$ after correcting the sign. This permits arbitrary weights modulo $D_0$.

This construction has extra freedom. Its final length is odd, and no product node has two even-length children. Indeed $n-j$ is even, each step uses one $L$ and only multiplies by singleton products, and the sign factor contains two lifts. We can force its final constant to be odd as an integer without disturbing the odd-modulus target or weight. Proceed up the construction tree. Require every odd-length node to have odd constant and every even-length node to have odd linear coefficient. Multiplication respects these requirements because no two even-length children are joined. A lift of an even-length child immediately gives an odd constant. Before a lift of an odd-length child we may multiply the child by $z^{2t}$ with $t$ any sufficiently divisible odd multiple or even multiple of the odd integer $d^kD_0$, increasing $k$ here to the needed local precision. This leaves the jet modulo $d$ and the weight modulo $D_0$ unchanged. Modulo two it adds $t$ to the quadratic coefficient of the child, whose constant is odd. Since the linear coefficient of the child is even, the quadratic coefficient modulo two determines the linear coefficient after lifting. Choose $t$ of the required parity. This completes the induction.

**Independent correction on the two side.** If $e>0$, let $A$ be the construction above. If $d=1$, take $A$ to be a singleton product with the requested weight modulo $D_0$. Its constant is odd. Section 3 realizes the jet $F/A$ modulo $2^e$ with the required even weight difference modulo $2^a$. If $d>1$, modify this latter construction so that its constant is one modulo $d$. In the construction tree this holds for singletons and passes to products. Before any unary lift of a child with constant one modulo $d$, multiply the child by $z^{2t}$ with $t$ divisible by a sufficiently large power of two. This preserves the local precision modulo $2^e$ and the weight modulo $2^a$ since $z$ has power-of-two order there. The linear coefficient increases by $2t$ modulo $d$, and we can therefore set the lifted constant to one modulo $d$.

Raise this modified correction to a positive power divisible by $d^k D_0$ and congruent to one modulo a sufficiently large power of two. Its jet modulo $d$ becomes one, its weight modulo $D_0$ becomes zero, and it preserves the desired jet and weight on the two side. Here the order of any unit jet modulo $2^e$ is a power of two by counting the units. Multiplying by $A$ finishes the construction. If $e=0$, the odd-side construction alone suffices except possibly for the power-of-two portion of the weight. For that portion use the same procedure with an auxiliary modulus two and any permitted lift of $F$.

## 5. Arbitrary constants and exact lengths

For the odd-length class take any permitted target $Q$. Apply the preceding construction to $F=1+u^2 z^{-2}Q$ through degree $k+2$ and then lift twice. This produces $Q$, since $[u]F=0$ and $L^2(F)=Q$. The reduction of $F$ has the required form because $z^{-2}\equiv1+v\bmod2$. For the even-length class start from $F=1+u z^{-1}Q$ and lift once. The reduction is of the required form since $Q\equiv uz\psi(v)$ when a parity condition applies. In both cases choose the initial weight to allow for the final lifts.

Finally fix an even multiple $M$ of the order of $z$ at the desired modulus and precision. For each permitted jet and each weight class modulo $M$ of the correct parity, we have a finite witness. Take the maximum of their lengths. Every larger length of the requested parity is attained by choosing the right class and adding singleton products of weight $M$ as often as needed. This proves the theorem.

## Reproduction

    python3 -EB literature/permutation_jets.py | diff -u literature/permutation_jets.txt -
