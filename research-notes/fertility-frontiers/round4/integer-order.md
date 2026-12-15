# Strict rearrangement of every positive integer common-fiber moment

Candidate paper proof for review. No priority or formal verification claim is made.

Let $C(w)$ count the inputs giving the same target $w$ under both hare and tortoise. Write
$$
 S_q(\boldsymbol{k})=\sum_{w\text{ of profile }\boldsymbol{k}} C(w)^q,
$$
listing positive multiplicities in descending letter order. Fix a positive **integer** $q$.

**Theorem.** For any adjacent pair with $1\le a<b$,
$$
 S_q(\ldots,a,b,\ldots)>S_q(\ldots,b,a,\ldots).
$$
In fact the difference is at least $(b+1)^q-(a+1)^q$. Thus ordering the profile from smallest to largest maximizes every such moment, with the reverse minimizing it. The conclusion also holds for normalized moments since the multinomial denominator is unchanged. The support statistic at $q=0$ has a separate weak comparison.

## Forests

If the maximum $z$ occurs $r$ times, an agreeing input must have the form $L z R z^{r-1}$ with $L,R$ below $z$. Indeed hare moves all maxima to the end, while tortoise emits the first maximum after the first two blocks between maxima (including the initial block), so every later block must be empty. Agreement then requires agreement in each of $L,R$ by length preservation. Conversely these conditions suffice. Thus the common output is the child outputs in order, then $z^r$. This binary tree of runs is unique for a given agreeing input by the first maximum.

For a target $w$, define $F_w(t)$ to count forests of common-input trees emitting $w$, with a factor $t$ per nonempty tree. Equivalently
$$
 F_w(t)=\sum_{w=w_1\cdots w_j,\ w_i\ne\epsilon} t^j\prod_i C(w_i),
 \qquad F_\epsilon(t)=1.
$$
For a fixed alphabet sum over all words, with commuting variables recording their contents:
$$
 R=\sum_w \mathbf z^{\mathrm{content}(w)}\prod_{i=1}^q F_w(t_i).
$$
Thus the coefficient of $M=\prod_i t_i$ for a given profile is exactly the required moment. Set
$$
 B=\prod_i(1+t_i),\qquad A=B-M,\qquad
 T(U)=[\mathbf t^{\ge0}]\,B^2 M^{-2}U,
$$
where truncation removes any monomial having a negative exponent of any $t_i$. All series are formal in content variables and have polynomial coefficients in the forest variables. In particular
$$
 T(DU)\ge D\,T(U)
$$
coefficientwise for nonnegative $D,U$, since delaying truncation can only recover terms.

## Insertion of the next largest letter

A run of a new maximum can end one or several trees. Its first tree absorbs the last zero, one or two trees from the preceding lower segment as children. The respective weights are $1,2,1$ because a single child may be placed on either side. In layer $i$ this removes zero, one or two powers of $t_i$, omitting illegal choices. In all layers together this is precisely $T$. The first root adds $M$, and each further identical letter either extends a terminal run or starts another tree in each layer, giving $B$. No tree can cross a maximum into a lower segment, as every tree must end at its maximum. The pre-run segment may be empty for the first run only, and each intervening segment must be nonempty. The trailing lower segment is arbitrary.

Consequently, writing $y$ for the new letter variable and $Y=yM/(1-yB)$ for a nonempty run, the new series is
$$
 R_y=R\left(1+\frac{Y\,TR}{1-Y(TR-1)}\right)
     =R\frac{1-yA}{1-yP}
     =R\left(1+\frac{yQ}{1-yP}\right),
 \qquad Q=M\,TR,\quad P=A+Q=B+M(TR-1).
 \tag{1}
$$
Here $TR$ means $T(R)$. Both $Q$ and $P$ are nonnegative since $TR$ includes the empty segment with coefficient one.

## A positive cone for adjacent pairs

Use $x$ for the larger letter and $y$ for the smaller. Let $h_r=\sum_{j=0}^r x^{r-j}y^j$. Work in the cone of nonnegative linear combinations of
$$
 (xy)^i y^j h_r,\qquad i,j,r\ge0,
$$
coefficientwise in the remaining variables. The cone is closed under multiplication by
$$
 h_u h_v=\sum_{l=0}^{\min(u,v)}(xy)^l h_{u+v-2l}.
$$
Every member satisfies $[x^a y^b]\ge[x^b y^a]$ for $a\le b$, because each generator has consecutive coefficients centered at or to the $y$ side of the middle. Every symmetric series increasing weakly from the ends to the middle in each homogeneous degree belongs to this cone, by successive inward differences. The operator $T$ preserves the cone since it acts by nonnegative weights in other variables.

## Two successive insertions

Begin with $R$ on the letters below the pair. Put $V=R\,TR$. By (1),
$$
 T(R_y)=TR+y\sum_{s\ge0} y^s T(M P^s V).
$$
Define $E(y)=\sum_{s\ge0} E_s y^s$ by
$$
 E_0=T(MV),\qquad E_s=T(MP^sV)-P\,T(MP^{s-1}V)\quad(s\ge1).
$$
All $E_s$ are nonnegative by delayed truncation. Substituting (1) twice gives
$$
 R_{y,x}=R\frac{(1-xA)(1-yA)}
 {(1-xP)(1-yP)-xyM E(y)}
 =R\sum_{m\ge0}(xyM)^m E(y)^m G_m(x)G_m(y),
 \qquad G_m(x)=\frac{1-xA}{(1-xP)^{m+1}}.
 \tag{2}
$$

For $m\ge1$, $G_m(x)G_m(y)$ is symmetric with coefficients increasing inward. In fact, letting $c_i=\binom{i+m-1}{m-1}$,
$$
 [x^i]G_m(x)=c_i\left(P^i+\frac{i}{m}QP^{i-1}\right)
$$
with the second summand absent at zero. For total degree $n\ge2$ the coefficient at indices $(i,j)$, $i+j=n$, is
$$
 c_ic_j\left(P^n+\frac{n}{m}QP^{n-1}
                 +\frac{ij}{m^2}Q^2P^{n-2}\right).
$$
Moving inward increases $ij$ and weakly increases $c_i c_j$ by binomial log concavity. The two smaller degrees are immediate. Since every $y^s$ is a generator, all terms with $m\ge1$ in (2) belong to the cone.

**Repair of the endpoint deficit.** The symmetric $m=0$ product alone fails the inward comparison. Combine it with the symmetric $m=1$ term using $E_0$. Suppress their common factor $R$. In degree $n\ge2$ the endpoint coefficient of $G_0(x)G_0(y)$ is $QP^{n-1}$, while each interior coefficient is $Q^2P^{n-2}$. The deficit is $Q A P^{n-2}$. The term $xyM E_0 G_1(x)G_1(y)$ contributes nothing at the endpoint and at least $M E_0 P^{n-2}$ at the first interior position. But
$$
 E_0=T(MV)\ge\left(\prod_i(2+t_i)\right)V\ge B\,TR\ge A\,TR.
$$
Indeed the first inequality keeps just the terms of $B^2/M$ that are already nonnegative in every exponent. Thus $M E_0\ge Q A$, closing the deficit. All further inward comparisons already hold for both terms. Their sum is therefore a symmetric cone member. With the remaining terms of (2), this proves cone membership for the whole series.

Every subsequent larger class preserves the cone by the last form of (1), since $P=A+M\,TR$ and $Q=M\,TR$ there use the updated series. This handles arbitrarily many higher letters without fixing their locations. Extracting $[M]$ and the other letter counts proves the weak comparison.

## Exact top formula, valid for real orders

Write $D=[\mathbf t^0]TR$ and fix the profile $L$ of the letters below the pair. Use $[L]$ for its content coefficient. For positive $a,b$, (1) gives
$$
 S_q(a,b,L)=[L y^b][\mathbf t^0]T(R_y)
 =[L M]B^2 P^{b-1} V
 =[L M]B^{b+1} V + (b-1)[L](D-1)D.
 \tag{3}
$$
Indeed the $x$ insertion contributes $M R_y T(R_y)(A+MT(R_y))^{a-1}$, whose coefficient at $M$ is just $[\mathbf t^0]T(R_y)$. For the last equality use $P=B+M(TR-1)$ and $[\mathbf t^0]V=D$. Products containing two explicit copies of $M$ cannot contribute.

Here is a scalar version of (3). Write $T_1$ for the one-variable operator, $d(v)=[t^0]T_1 F_v$, and
$$
 e(u,v)=[t] F_u T_1 F_v,\qquad
 f(u,v)=[t^0] F_u T_1 F_v=\mathbf1_{u=\epsilon}d(v).
$$
Over ordered lower words $u,v$ of combined content $L$,
$$
 S_q(a,b,L)
 =\sum_{u,v}\big(e(u,v)+(b+1)f(u,v)\big)^q
 +(b-1)\sum_{u\ne\epsilon,v} \big(d(u)d(v)\big)^q.
 \tag{4}
$$
For integer $q\ge1$ this follows by factoring (3) across layers. A direct description confirms the identity for every real $q>0$ and for support at $q=0$ with $0^0=0$. Recall that $d(v)=\sum_{v=v_1v_2}C(v_1)C(v_2)$, counting two ordered child slots with $C(\epsilon)=1$.

Every supported target ends with $x^a$. Before it there are at most two runs of $y$ since each nonempty child containing $y$ ends in a single such run.

* For a single run the target is $v y^b u x^a$. If $u$ is nonempty, the left child must emit $v y^b$ and the right child $u$, giving $d(v) C(u)=e(u,v)$. If $u$ is empty, a left child ending in any positive number of copies of $y$ gives $b$ choices with $d(v)$ possibilities each. The case of an empty left child adds $d(v)$ more. The remaining possibility is a nonempty left child emitting only lower letters, accounting for $\sum_{v=rs,\,r\ne\epsilon} C(r)d(s)=[t]T_1 F_v=e(\epsilon,v)$. The coefficient identity follows by expanding into one, two or three nonempty trees with weights $1,2,1$.
* For two runs the target is $u y^i v y^{b-i}x^a$ with $v\ne\epsilon$ and $1\le i<b$. The split between the children is forced, with $d(u)d(v)$ choices. Interchanging the dummy names $u,v$ yields the second sum in (4).

Thus every positive count for profile $(b,a,L)$ can be matched to at least as large a count for $(a,b,L)$. All positive real orders are strict, taking $u=\epsilon$ in the first sum and a sorted $v$ with $d(v)>0$.

For $q\ge1$ real, the first sum at $u=\epsilon$ gains at least $((b+1)^q-(a+1)^q)d(v)^q$ by monotonicity of the increment in the offset $e$. Also $d(v)$ counts the common inputs for $v$ followed by one fresh maximum. Thus
$$
 S_q(a,b,L)-S_q(b,a,L)\ge ((b+1)^q-(a+1)^q)S_q(1,L).
$$

## Quantitative bound with arbitrary higher classes

Let $H$ list the classes above the pair and again suppose $q$ is a positive integer. Then
$$
 S_q(H,a,b,L)-S_q(H,b,a,L)
 \ge S_q(H,1)\big(S_q(a,b,L)-S_q(b,a,L)\big)
 \ge S_q(H,1)((b+1)^q-(a+1)^q)S_q(1,L).
 \tag{5}
$$
For the first inequality view all subsequent insertions as an operator $\Phi_H$ on the starting series $R_{y,x}$. Its expansion by (1) uses only addition, multiplication and $T$ with nonnegative coefficients independent of $x,y$. At any fixed higher content the expansion is finite. Split
$$
 R_{y,x}=1+M W+U,\qquad W=[M]R_{y,x}.
$$
All three terms lie in the cone since this simply separates forest degrees, with degree zero consisting of the empty forest. In the expansion retain terms using $M W$ exactly once and $1$ for all remaining occurrences of the starting series. The discarded terms are still in the cone. The retained part equals
$$
 W\,[z]\Phi_H(1+zM),
$$
since $W$ is free of the forest variables and passes through every $T$. The coefficient $[M,H,z]\Phi_H(1+zM)$ counts $S_q(H,1)$ by viewing $z$ as a fresh smallest letter occurring once. Indeed its initial series is $1+zM+O(z^2)$. Taking the desired coefficients now proves (5).

Both extra factors in (5) are positive by sorted outputs. More explicitly $S_q(H,1)\ge 2^{q|H|}$ where $|H|$ is the number of classes, by placing a nonempty single child on either side at each successive maximum. The bound is attained with no other letters. The argument in (5) uses integer $q$ and does not establish arbitrary adjacent rearrangement at nonintegral orders.

## A consequence for the upper tail

For a fixed strict swap, let $\delta_j$ be the number of targets with common count $j$ on the favored side minus that number on the other side. Write $J=\max\{j\ge1:\delta_j\ne0\}$. This set is nonempty by the strict first moment. Then $\delta_J>0$, since dividing the moment difference by $J^q$ and taking $q$ through the positive integers gives the nonzero limit $\delta_J$. Thus the list of positive counts in decreasing order, padded by zeros, improves strictly in lexicographic order. In particular the largest common count cannot decrease.

If $N$ is the number of target words of the prescribed profile and $J>1$, then for any real $q>0$,
$$
 \sum_{j\ge1}\delta_j j^q\ge J^q-N(J-1)^q.
$$
This is positive whenever $q>\log(N)/\log(J/(J-1))$. For $J=1$ the difference is constant and positive. These thresholds are per profile and give no uniform bound for nonintegral orders.
