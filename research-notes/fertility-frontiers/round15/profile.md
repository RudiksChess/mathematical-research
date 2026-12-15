# Two parameters for a reversed maximum above common hare rules

Fix a top letter $m$ with $k\ge2$ copies, with arbitrarily many lower letters available. The first map splits inputs recursively at the **last** maximum for $m$ and the **first** maximum for lower letters. The second always uses the first maximum. Thus the signs are TH at the top and HH below in the [letter-dependent model](../round7/mixed.md). Let $F,G$ count the two fibers. Either allow each used lower letter once or twice ($g=1$), or require each exactly twice ($g=2$). Labels may be omitted.

Fix $n\ge1$. Write $R_n(Y)$ for the number of distinct positive values $G\le Y$ at $F=n$. Put
$$
 d=k-1,\qquad Z=(1-t)^{-1},\qquad K=1+t^2 Z.
$$

**Theorem.** There is an explicit finite nonempty set $\mathcal Q_n$ of integer polynomials with constant term $n$, the same for both choices of $g$. Write $q_i=[t^i]Q$. The following statements hold.

* For $k=2$ the row eventually consists of the classes $q_1\bmod n$ for $Q\in\mathcal Q_n$. These are exactly the binary hare cut residues $D_H(V)\bmod n$ on words of multiplicity at most two with $H(V)=n$.
* For $k=3$, $R_n(Y)=\rho Y+O(\sqrt Y)$ with an explicit rational $\rho\ge1/(3gn)$ given in Section 4.
* For $k\ge4$, let $J$ count classes in $\mathcal Q_n$ modulo
$$
 Q\sim Q'\quad\Longleftrightarrow\quad
 Q\equiv Z^hK^bQ'\pmod{t^{d+1}}
 \quad\text{for some } h,b\in\mathbb Z,\qquad h+b\equiv0\pmod g .
$$
Then
$$
 R_n(Y)=\frac{J}{6g}\left(\frac{d!Y}{n}\right)^{2/d}
           + O\big(Y^{1/d}\big). \tag{1}
$$

All error constants may depend on the fixed row and top multiplicity. The congruence is a finite test because the coefficients of $t,t^2$ successively determine $h,b$. The [common tortoise model](../round14/profile.md) has exponent $1/d$. Here a second integer parameter contributes a full additional power of $Y^{1/d}$ for every $d\ge2$, including **positive density** at $k=3$. For instance at $n=1$, $\mathcal Q_1=\{1\}$, so $\rho=1/(3g)$ and $J=1$.

Section 6 allows arbitrary lower multiplicity sets with at least one repeated size. It gives positive lower density for every row of uniform words, at every $k\ge2$.

## 1. Extracting the two parameters

Use the lower hare score $H$, its weak cut sums $C_i$ into $i+1$ pieces and $P_X=\sum_i C_i(X)t^i$ with order $v_X$ and leading count $\lambda_X$. Put
$$
 Q_X=t^{-v_X} Z^{-|X|-1}P_X.
$$
For nonempty $X$ this is a polynomial. A factorization into $r$ nonempty pieces with weight equal to the product of their scores contributes that weight times $t^{r-1} Z^{r+1}$ to $P_X$ by inserting empty pieces. Positive weights require $v_X\le r-1\le |X|-1$.

Positivity of the second count forces $W=Xm^k$, giving $F=C_1(X)$ and $G=C_k(X)$. By the [length inequality](../round7/mixed.md#1-cut-data-and-a-length-inequality), $v_X=0$ requires $|X|\le 2n-3$ for nonempty $X$. Ignore these finitely many values and the empty prefix. Then $v_X=1$, $\lambda_X=n$.

In a nonempty word use the following decomposition.

* Constant runs have $Q=1$ and order zero. At a forced cut $A|B$, $P_{AB}=tP_A P_B/Z$, so $Q$ multiplies and the orders add plus one. Use a cut after the last maximum if the word ends lower. If the maximum is separated, cut after its first occurrence. A positive hare interval cannot cross either cut.
* Otherwise the word is $U y^c$, $U$ nonempty below $y$, $c=1,2$. With $S_i P=\sum_{j\ge0}[t^{j+i}]P\cdot t^j$ the [terminal formulas](../round8/upper.md#1-local-computations) are
$$
 P_{Uy}=Z S_1P_U,\qquad P_{Uyy}=Z S_2P_U+tZ^2 S_1P_U .
$$
If $v_U\ge c$ the order drops by $c$. For $c=1$ the polynomial $Q$ is unchanged, while for $c=2$ it acquires the factor $Z^{-1}K=1-t+t^2$. Otherwise stop at $V=U y^c$. This word has $H(V)=p=C_c(U)\ge2$ and $|V|\le2p-1$, again by the length inequality.

Let $\mathcal Q_n$ contain all products of the stopping polynomials $Q_V$ with $\prod p=n$, the empty product at $n=1$. Each factor is taken on its own alphabet with multiplicities at most two, so the length bound gives a finite enumeration up to relabelling. A tight word of length $n-1$ followed by a fresh maximum gives a stop at $p=n$ for $n\ge2$. Such a tight word is obtained by starting with a singleton or a doubled letter and repeatedly adding a larger singleton on the left and a still larger one on the right. Its cut series is $Z^n$.

Write $j$ for the number of inherited double runs, $s$ for the number of inherited single runs, and $l$ for the number of leaves including stops. The forced binary cuts number $l-1$. Hence $1=l-1-s-2j$, and $L=|X|\ge l+s+2j\ge4j+2$. Put $a=L-j$. Every remaining second count has the form
$$
 f_Q(a,j)=[t^d] Z^{a+1}Q K^j,\quad Q\in\mathcal Q_n,\quad
 j\ge0,\quad a\ge3j+2,\quad a+j\equiv0\pmod g . \tag{2}
$$

## 2. Filling the parameter region

Conversely every tuple in (2) with $a\ge3j+C_n$ occurs, where one may take $C_n=4n+16$. We give details because uniform multiplicities could otherwise remove a substantial part of the region.

Place the stopping words on disjoint descending alphabets and combine them left to right by $A B y$ with $y$ fresh above both. The boundary $A|B$ is forced, and the new maximum restores order zero and multiplies the normalized polynomials. This gives a positive word $A$ of length at most $2n-1$ since $\sum p_i\le\prod p_i$ for $p_i\ge2$. For an empty product use a singleton. Thus $Q_A=Q$.

For $g=1$ prepend a larger singleton, giving order one. At any time prepend one or two copies of a new high letter and append a higher fresh singleton. This preserves order and $Q_X$ and adds two or three letters. To increase $j$ by one, prepend two fresh singletons in descending order above everything and append two copies of a fresh maximum. Two forced cuts and one inherited double run give the desired factor and add four letters. Every sufficiently large excess length is available.

For $g=2$ first replace $A$ by $u A v$ with $v>u>\max A$. This keeps $Q_A$ and gives at least two singleton labels, including its new maximum. Form $B$ using each singleton label exactly once. In increasing order, start with the smallest if there are oddly many, and otherwise start with a doubled fresh minimum. Wrap successive remaining pairs around this base, the smaller on the left. Then $B$ is tight. Both $A,B$ end at the same maximum, which occurs only at their ends, and $|B|>1$. Thus $A|B$ is forced for hare. The word $X=A B$ is double uniform, has order one and $Q_X=Q$.

Before forming $B$ we may repeat $A\mapsto u A v$ with fresh increasing upper letters. This adds four to $|A B|$ each time. Alternatively, once use $A\mapsto u^2 A v$. It adds three to $|A|$ and one to the number of singletons, so the length of $B$ changes by $-1$ or $3$. This gives the other even residue modulo four at a cost of at most six. The initial length before optional changes is at most $4n+4$.

To add two to $j$, replace the two positive blocks simultaneously by
$$
 A'=u v A y^2,\qquad B'=u v B z^2,\qquad
 y>z>u>v>\max(A B)
$$
with fresh letters. Each block gains two forced cuts followed by an inherited double run. The boundary $A'|B'$ is forced and the total length increases by eight. For one final odd step replace just $A$ by $u^2 v^2 A y^2$ with fresh $y>u>v>\max(A B)$, adding six. Thus every required even length $L\ge4j+C_n$ is covered.

The same constructions work with any prescribed starting $A$ of positive score $n$, length at most $2n$ and multiplicities at most two, using its own $Q_A$.

## 3. Counting for $d=1$ and $d\ge3$

For $d=1$ we obtain $n(a+1)+q_1$. All large $a$ are available by choosing $j=0$ or $1$ to meet the congruence. For arbitrary $H(V)=n$, apply the decomposition of Section 1 at order zero. Each inherited double run changes the linear coefficient by a multiple of $n$, as does multiplication by $Z^{|V|+1}$. Hence $D_H(V)\bmod n$ belongs to the catalogue residues. Every catalogue element comes from an actual positive word by Section 2.

Suppose now $d\ge3$. Set $A_Y=(d!Y/n)^{1/d}$. Uniformly in (2),
$$
 f_Q(a,j)=n a^d/d!+O((a+1)^{d-1}).
$$
This follows from $K^j=\sum_i\binom ji t^{2i}Z^i$. The cutoff $f_Q\le Y$ thus differs from $a\le A_Y$ by $O(1)$ layers, each containing $O(A_Y+1)$ tuples. The two parameter regions of Sections 1 and 2 differ by $O(1)$ points per layer. Each catalogue entry supplies $A_Y^2/(6g)+O(A_Y)$ tuples. Equivalent entries differ only by a fixed translation of the two parameters, preserving the congruence and changing $O(A_Y)$ boundary tuples. Use one representative per class.

We show that the remaining collisions, excluding identical tuples, cost only $O(A_Y)$. Write a collision as
$$
 f_Q(a,j)= f_{Q'}(a+h,j+b).
$$
The common leading term implies $h=O(1)$. Fix $h$ and put $U=Z^h Q'$, $c=[t]\,(Q-U)$. We know $b=O(a)$ and $h+b\equiv0\pmod g$. The difference is
$$
 E(j)=[t^d]Z^{a+1}K^j(Q-U K^b)
 =\frac{c a^{d-1}}{(d-1)!}-\frac{nb a^{d-2}}{(d-2)!}
     +O(a^{d-2}). \tag{3}
$$
Indeed $Q-U K^b=(Q-U)-b t^2 Z U-\sum_{i\ge2}\binom bi t^{2i} Z^i U$. Each additional factor with index $i$ costs $2i$ degrees and gains at most $i$ powers of $a$. This expansion also holds for negative $b$ by formal binomial series. Thus only $O(1)$ integer candidates $b=c a/(n(d-1))+O(1)$ occur at each large $a$.

For a fixed candidate $E(j)$ is polynomial in $j$ of degree at most $\lfloor d/2\rfloor$. If identically zero, its difference $E(1)-E(0)$ vanishes, and this is $[t^{d-2}]Z^{a+2}(Q-U K^b)$. For $d=3$ this is $c$. For $d\ge4$ the same estimate as (3) at degree $d-2$ gives $b=c a/(n(d-3))+O(1)$. In either case this forces $c=0$ for large $a$, and then $b=O(1)$. For each of these fixed shifts, $E(0)$ is a polynomial in $a$. It vanishes for only finitely many $a$ unless $Q\equiv U K^b\bmod t^{d+1}$, since the binomial basis has distinct degrees. Such an equivalence has already been removed, and for $Q=Q'$ it forces $h=b=0$. Thus each nontrivial candidate costs $O(1)$ pairs per layer. This proves (1).

## 4. The density at $d=2$

Here the output is $B_Q(a)+nj$, where
$$
 B_Q(a)=n\binom{a+2}{2}+q_1(a+1)+q_2,\quad
 c_Q=3/2+q_1/n,\quad M=gn.
$$
For $0\le r<2M$ and $0\le s<M$ let $I_{r,s}$ be the union, intersected with $[0,1]$, of the intervals
$$
 [c_Q-h,c_Q-h+1/3]\quad (Q\in\mathcal Q_n,\ h\in\mathbb Z)
$$
for which $B_Q(r-h)-n(r-h)\equiv s\pmod M$. Only finitely many intervals meet $[0,1]$. With length denoted by bars,
$$
 \rho=\frac1{2M^2}\sum_{r,s}|I_{r,s}|.
$$

Indeed write $\sqrt{2y/n}=R+x$ for integer $R$ and $0\le x<1$. A representation of $y$ requires $a=R-h$ with bounded $h$. Then
$$
 \frac{y-B_Q(a)}{n}=R(x+h-c_Q)+O(1).
$$
For this to be an integer $j\equiv-a\pmod g$ requires exactly the stated congruence with $s=y\bmod M$, $r=R\bmod 2M$. The quadratic $B_Q(a)-na$ is periodic modulo $M$ with period $2M$. The remaining inequalities on $j$ produce the indicated interval up to $O(1/R)$ endpoint uncertainties, which cover only $O(1)$ integers $y$ per layer. For fixed $R,s$ each interval union contributes $nR|I_{r,s}|/M+O(1)$ integers by the quadratic change of variable. Summing over complete layers, with $O(\sqrt Y)$ cost for the last one, proves the density formula. A single $Q$ covers total interval length $1/3$ per $r$ over all $s$, giving the lower bound.

## 5. Relation to joint hare and tortoise counts

In each row $n\ge2$ one may restrict the **construction** to starting words $V$ with multiplicities at most two,
$$
 H(V)=n,\qquad T(V)>0,\qquad |V|\le2n,\qquad \gcd(D_H(V),n)=1 .
$$
Use $Q_V$ in Section 2. For this subfamily the same counting formulas apply with the restricted catalogue, with zero density if empty. For $k=2$ its density is exactly the $n$th summand of the [residue inventory $W$](../round14/growth.md). The full row permits nonpositive tortoise scores in its starting words.

For any fixed $k\ge4$ and either $g$, let $J_n^*$ count the restricted classes in (1). Then
$$
 \limsup_{y\to\infty}\frac{\log(1+W(y))}{\log y}>0
 \quad\Longleftrightarrow\quad
 \limsup_{y\to\infty}\frac{\log(1+\sum_{2\le n\le y}J_n^*)}{\log y}>1.
$$
For the forward implication distinct binary residues give inequivalent classes. Partial summation shows that a cumulative class count at most $y^{1+o(1)}$ would give $W(y)=y^{o(1)}$ in the upper-bound sense. Conversely suppose the left limsup is zero. The [higher-coefficient lemma](../round14/growth.md#1-higher-coefficients-and-bounded-orders-modulo-primes) bounds the number of order-$d$ classes of $P_V$ up to powers of $Z$ by $O_\epsilon(y^{1+\epsilon})$ for every $\epsilon>0$, since coprimality bounds every prime order by one. Passing to $Q_V$ only changes a power of $Z$. Allowing $K$ and imposing the shift congruence gives at most $g$ times as many classes, by splitting any $Z$-orbit according to its shift modulo $g$. This proves the equivalence. It does not establish positive power growth of $W$.

**The intermediate density also detects power growth.** For $k=3$ let $\rho_n^*$ denote the restricted density, $m_n$ the number of distinct unit residues in the restricted catalogue and $J_n^*$ the number of restricted classes using the same equivalence at $d=2$. With $\tau$ the number of divisors,
$$
 \frac{m_n}{3gn\tau(n)}\le\rho_n^*\le\frac{J_n^*}{3gn}. \tag{5}
$$
The upper bound follows by summing the individual densities, since equivalent entries differ only by a translation in the parameters. For the lower bound choose one $Q$ per distinct residue. Choose $r,s$ uniformly as in Section 4 and $x$ uniformly on $[0,1]$, independently. Let $N$ count how many chosen $Q$ cover $x$ at $(r,s)$. Then $\mathbb E N=m_n/(3gn)$. For fixed $x$ and $Q$ at most one shift $h$ is possible. If $Q,Q'$ both cover the same $x$ geometrically, their required values of $s$ can agree only when
$$
 B_Q(r-h)-n(r-h)\equiv B_{Q'}(r-h')-n(r-h')\pmod{gn}.
$$
Subtracting the quadratics gives a linear congruence whose slope is $\delta=q_1-q'_1$ modulo $n$. Hence agreement has probability at most $\gcd(\delta,n)/n$ over $r$, already on reducing modulo $n$. Conditional on agreement, the common $s$ has probability $1/(gn)$. For each fixed $Q$ the shifts in slopes $\delta$ are distinct modulo $n$ as $Q'$ varies, including the diagonal. Since
$$
 \sum_{\delta\bmod n}\gcd(\delta,n)\le\sum_{e\mid n} e(n/e)=n\tau(n),
$$
integrating over the arc of length $1/3$ for $Q$ gives $\mathbb E N^2\le\tau(n)\mathbb E N$. Cauchy–Schwarz proves (5), including the empty case directly. The elementary estimate $\tau(n)=O_\epsilon(n^\epsilon)$ follows by bounding $j+1\le p^{\epsilon j}$ for sufficiently large primes $p$, with a fixed multiplier for each smaller prime. Thus $\sum_{2\le n\le y}\rho_n^*$ has positive power growth along a sequence exactly when $W(y)$ does, by (5), partial summation, and the same higher-coefficient lemma applied at order two.

## 6. All lower multiplicity sets containing a repeated size

Keep the TH top of multiplicity $k$, HH below, and $d=k-1$. Allow each used lower letter independently any multiplicity in $S\subseteq\mathbb N_{>0}$, with $M=\sup S\ge2$ possibly infinite. Put $D=\min(M,d)$.

**General growth theorem.** For every fixed $n\ge1$,
$$
 R_n(Y)=\Theta\big(Y^{D/d}\big).
$$
Thus a positive lower density holds exactly when $M\ge k-1$. In particular this holds for **every uniform multiplicity $k$**. The theorem gives an order of growth. Existence of a limiting density at the new positive-density cases is left open. When $S=\{1\}$, the [permutation case](../round14/profile.md#5-distinct-lower-letters) applies instead.

### The coefficient coordinates

First fix a finite cap $M$. At a terminal run $y^c$ over nonempty $U$ below $y$, the general formula is
$$
 P_{U y^c}=Z S_c P_U+\sum_{i=1}^{c-1} t Z^{i+1} S_{c-i} P_U.
$$
Indeed the first piece meeting the terminal run takes $c-i$ copies. If it has $j$ preceding pieces, stripping its copies gives $C_{j+c-i}(U)$ by the hare inverse rule. The remaining $i$ copies split weakly among trailing slots. Their generating function by number of slots is $Z$ for $i=0$ and $\sum_{r\ge1}\binom{i+r-1}{r-1}t^r=tZ^{i+1}$ otherwise.

For the decomposition of Section 1, cut after the last maximum if followed by a lower suffix. If the maximum has separated runs, cut just before the gap preceding the final run. Every crossing interval ends lower or contains separated maxima. For an inherited terminal run $v_U\ge c$ the order drops by $c$ and $Q$ acquires the factor $Z^{1-c}K_c$, where
$$
 K_c=1+\sum_{i=1}^{c-1}t^{i+1} Z^i,\qquad
 E_r=K_r/K_{r-1}=1+t^r+O(t^{r+1})\quad(r\ge2).
$$
Here $K_1=1$ and $K_2=K$. For a stop $v_U<c$ the positive count $p=C_c(U)$ is at least two, and the length is bounded by $2p-3+M$. Thus we have a finite catalogue of products $Q$ as before with local multiplicities at most $M$.

Let $m_c$ be the numbers of inherited runs of each size, $a=L-\sum_c(c-1)m_c$, $j_r=\sum_{c\ge r}m_c$. The order-one condition gives $l=2+\sum_c c m_c$ leaves, so
$$
 a\ge 2+\sum_c(c+1)m_c,\qquad
 G=[t^d]Z^{a+1}Q\prod_{r=2}^{D} E_r^{j_r}. \tag{4}
$$
The coefficient ignores factors starting above degree $d$. Each parameter $j_r$ lies between zero and $a$. The leading term is $n a^d/d!+O((a+1)^{d-1})$, proving the upper bound by counting possible tuples. For $M=\infty$ the upper bound is simply $R_n(Y)\le Y$.

**Bounded number of representations in the coordinates (4).** A given output determines $a$ to within $O(1)$ by taking its $d$th root, for any fixed $Q$. After fixing $a,j_2,\ldots,j_{r-1}$, subtract the value computed with the remaining parameters zero. The difference is
$$
 \frac{n a^{d-r}}{(d-r)!}\,j_r+O(a^{d-r}).
$$
In fact the first term from $E_r^{j_r}$ is $j_rt^r$. Every higher monomial from one choice costs at least one further degree. Every additional choice from any $E_s^{j_s}$ costs at least two degrees for at most one power of $a$. A first choice at $s>r$ already contributes only $O(a^{d-r})$. Thus there are $O(1)$ candidates at each stage, including at $r=d$. The constants are uniform for fixed $n,M,k$. This controls collisions between parameter tuples without counting word histories.

### A uniform construction for every $M\ge3$

For unbounded $S$ choose and fix any $M\in S$ at least $\max(3,d)$. For finite $S$ take $M=\max S$. The case $M=2$ follows from Sections 1–4 by using only double lower labels. Assume $M\ge3$.

Start with a positive word of count $n$, a singleton at $n=1$ and otherwise the tight word followed by a fresh maximum from Section 1. For each $2\le c\le D$ choose a number $b_c$ between zero and $B$. Apply $b_c$ operations of the following kind, in any fixed order. Prepend $c$ fresh singletons in descending order above everything, and append $c$ copies of a still larger fresh label. The $c$ forced cuts and one inherited run restore order zero and contribute $Z^{1-c}K_c$. Call the resulting word $A$. It has multiplicities at most $M$.

We complete $A$ while preserving its normalized polynomial up to **one fixed extra inherited run**. Use the join $[U,V]_x=UVx$ for positive words with $U$ ending above $V$ and $x$ fresh above both. This multiplies their normalized polynomials. The following adapts the [complementary construction](../round14/mixed.md#2-two-complementary-tight-words).

1. Start $L$ by joining a fresh run of length $M$ above $A$ to $A$. Continue joining right leaves, one run of missing copies for each underfilled symbol in $A$, then $b_0$ fresh runs of length $M$ with $0\le b_0\le B$. The right leaves are below the initial run. The roots are fresh and increasing above it. Thus $Q_L=Q_A$.
2. Write $y_1>\cdots>y_s$ for the roots of $L$, choose $p>h_1>h_2>\max L$, and put $(q_1,\ldots,q_{s+2})=(h_1,h_2,y_1,\ldots,y_s)$. Choose fresh runs $U_1,U_2,U_3$ of length $M$ below all roots, with $U_3$ above $U_2$. Form
$$
 R_{s+2}=[U_3,U_2]_{q_{s+2}},\quad
 R_{s+1}=[R_{s+2},U_1]_{q_{s+1}},\quad
 R_i=[R_{i+1},y_i^{M-2}]_{q_i}\quad(i=s,\ldots,1).
$$
Then $R=R_1$ is tight because $q_i>q_{i+1}>y_i$. It supplies $M-1$ copies of each $y_i$ and one of each $h_1,h_2$.
3. Put $P=[h_1^{M-1},h_2^{M-1}]_p$. Take $M-2$ more fresh runs $V_i$ of length $M$ on descending labels below $L$. Concatenate
$$
 X=p^{M-1}\ P\ R\ L\ V_1\cdots V_{M-2}\ w^M
$$
with $w$ fresh above all and below $m$. All multiplicities in $X$ are $M$. The $M+2$ displayed blocks before $w^M$ are positive. Within the prefix before $w^M$, the first boundary is forced since any crossing interval ends lower or includes separated copies of $p$. Each other boundary there is forced by strict dominance over everything to its right. Thus the order before $w^M$ is $M+1$, and afterwards it is one. The normalized polynomial is $Q_A Z^{1-M}K_M$.

Append $m^k$. In (4) the coordinates $j_r=1+\sum_{c=r}^D b_c$ determine all the $b_c$ for $c\ge2$. For these fixed choices, increasing $b_0$ by one adds exactly two distinct lower labels, one leaf and one root, so $a$ increases by $2M$. Thus $(B+1)^D$ choices give distinct tuples with $a=O(B+1)$. The bound follows since the number of labels of $A$ and its number of deficits are both $O(B+1)$ and $M$ is fixed. By bounded representation these tuples yield $\gg B^D$ distinct outputs of size $O((B+1)^d)$. Choosing $B$ a sufficiently small constant times $Y^{1/d}$ proves the lower bound.

## Checks

[profile.py](profile.py) compares the coefficient description and constructions with direct inverse cuts, tests collision classes, evaluates the density formula using rational intervals, and checks uniform constructions of Section 6. Run `python3 -B profile.py` here. See [recorded output](profile.txt). These finite checks do not replace the asymptotic arguments.
