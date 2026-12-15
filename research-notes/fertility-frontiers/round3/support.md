# Rearranging multiplicities increases common support

Candidate proof for independent review. Write $C(w)$ for the number of inputs whose hare and tortoise outputs are both $w$. A tree is a common-input tree, with a maximal run at the root and smaller labels in the two child trees, so every output has the form left postorder, right postorder, root run.

**Theorem.** Let $X>Y$ be adjacent letter values. For $a\le b$, the number of targets with $C(w)>0$ and counts $(a,b)$ for $(X,Y)$ is at least the corresponding number for $(b,a)$, with all other counts fixed. The comparison may be equality. Hence the largest support occurs with smaller multiplicities on larger letters, and the smallest with the reverse order.

## Forest cost

For a word $w$ let $d(w)$ be the least number of nonempty common-input tree postorders whose concatenation gives $w$. This number exists by using singletons, $d(\epsilon)=0$, and support means $d\le1$. If $Z$ is the highest available letter, write
$$
 w=U_0 Z^{r_1} U_1\cdots Z^{r_p} U_p
$$
with runs nonempty, all $U_i$ below $Z$, interior $U_i$ nonempty. Then
$$
 d(w)=d(U_p)+\sum_{i=0}^{p-1}\left(1+(d(U_i)-2)_+\right).
$$
Indeed every tree containing $Z$ ends with its terminal copies, so no tree crosses a run into a lower part. In a segment $U Z^r$, the first tree containing $Z$ must absorb a suffix of $U$ formed from at most two child postorders. All later trees contain only $Z$. Hence the stated bound, attained by feeding the last at most two trees in a minimal forest of $U$ to a single root run.

Fix the letters above $X$ in their target order, with a nonempty intervening lower word in each internal gap between successive runs of the same higher letter. More precisely, fix the higher subsequence and the pattern of empty versus nonempty gaps before, between and after its letters. The support condition for the full word is a decreasing event in the vector of forest costs of the nonempty gaps over the alphabet at most $X$. This follows by successive application of the formula from the highest letter down, since each higher run is fixed and each operation is nondecreasing in lower costs.

## Two-letter transform of a segment

Use commuting content variables for the letters below $Y$ and a variable $t$ for forest cost. Let $R(t)$ sum all lower words, including the empty word, with weight their content monomial times $t^{d}$. Let $T$ act linearly by $T(t^j)=t^{(j-2)_+}$. Write $D=TR-1$. On adjoining a new largest letter with run variable $Y$ (eventually substitute $Y=y/(1-y)$), the forest-cost formula gives
$$
 R_Y=R\frac{1+tY}{1-PY},\qquad P=tD.
$$
Indeed the first run and its preceding lower segment contribute $Yt(1+D)$, each further run contributes $YtD$ and the trailing lower segment contributes $R$.

Put $V=R(1+D)$, $v=[t^0]V$, $A=tT(tV)=V-(1-t)v$. The series $V,v,A$ have nonnegative coefficients. The transition from $A$ to $V$ moves just the mass $v$ from cost one to cost zero, at fixed content. Since $R_Y=R+tYV/(1-PY)$ and $T(t^j W)=t^{j-2}W$ for $j\ge2$,
$$
 t(TR_Y-1)=P+Y A+\frac{Y^2 P V}{1-PY}.
$$
Adjoining $X$ next therefore gives
$$
 R_{Y,X}=\frac{R(1+tY)(1+tX)}
 {(1-PX)(1-PY)-XY[A+PY(V-A)]}.
$$
These identities hold in formal series, with $X,Y$ counting runs. Expand the denominator as a geometric series in the subtracted term. For each $m\ge0$ the summand is
$$
 R(1+tY)(1+tX)(XY)^m
 \frac{[A+PY(V-A)]^m}{(1-PX)^{m+1}(1-PY)^{m+1}}.
$$
For the fraction alone, the coefficient of $X^iY^j$ equals
$$
 P^{i+j}\binom{m+i}{m}
 \sum_{l=0}^{\min(j,m)}\binom ml\binom jl A^{m-l}V^l.
$$
This follows by expanding $[A(1-PY)+PYV]^m$. Equivalently it is
$$
 P^{i+j}\binom{m+i}{m}\binom{m+j}{m}
 \mathbb E[A^{m-L}V^L],
$$
where $L$ counts special objects in a uniform sample of $m$ from $m$ ordinary and $j$ special objects. As $j$ increases, one may insert each extra special object uniformly into a random ordering and take the first $m$. Thus $L$ can only increase. The conditional forest cost in the expectation can only decrease, because replacing any $A$ by $V$ preserves all content weights and shifts some costs down by one.

## Combining segments

Fix in each gap the index $m$, the sum $i+j$, and the degree chosen from $(1+tY)(1+tX)$ (zero, one or two). Exclude empty segments where prescribed, by fixing their content and run totals. These restrictions are unchanged by exchanging $X,Y$. Each fraction contributes a discrete choice of $j$ with symmetric log-concave weights
$$
 w(j)=\binom{m+i}{m}\binom{m+j}{m},\quad i+j\text{ fixed},
$$
since each binomial sequence has decreasing successive ratios. A numerator of degree one contributes an additional fair binary choice, preserving the cost factor $t$. The other numerator terms and $(XY)^m$ have balanced run counts. Each distribution of lower content can be fixed in advance within each factor. Both $A$ and $V$ have identical content weights at $t=1$, so it never changes the choice probabilities. Equivalently one may first sample the cost and content from $V$ and shift its zero cost to one whenever $A$ is used. All factors outside the displayed weights are then independent of the choices at $t=1$.

For independent choices with these weights, increasing the total number of $Y$ runs by one allows a coupling with every choice coordinate nondecreasing, as justified below. The total mass at complementary run totals is identical by symmetry. Thus, when there are at least as many $Y$ runs as $X$ runs, the coefficient for support is at least the coefficient for the reversed run counts, since support is decreasing in the gap costs. Summing the fixed parameters preserves the inequality.

Finally replace run variables by $X=x/(1-x)$ and $Y=y/(1-y)$. For any $0<u<v$ the coefficient difference favoring $(a,b)$ over $(b,a)$ for $X^uY^v$ is
$$
 \binom{a-1}{u-1}\binom{b-1}{v-1}-
 \binom{a-1}{v-1}\binom{b-1}{u-1}\ge0.
$$
Indeed the ratio of the upper-index-$v$ column to the upper-index-$u$ column increases in the available count by the falling factorial formula. Absent classes are harmless, since the two ordered alphabets then differ only by a relabeling. Pairing the run monomials proves the theorem.

## Coupling lemma

For independent integer variables with positive log-concave weights on finite intervals, the joint law conditional on their sum $s$ admits a coordinatewise nondecreasing coupling with that at $s+1$, when both are feasible.

To see this for two variables, the conditional mass of the first at $i$ is proportional to $p_i q_{s-i}$. Increasing $s$ multiplies the masses, up to normalization, by the nondecreasing ratio $q_{s+1-i}/q_{s-i}$. The support endpoints also move to the right or stay put. Thus the conditional CDF decreases (the mass difference crosses from negative to positive at most once). Applying the same fact to the second variable shows that the first increases stochastically by at most one. A common uniform quantile therefore couples the two first coordinates with increments zero or one, giving the same for the complementary coordinates.

For induction group all but one coordinate into a single sum, couple the groups, and conditionally use the inductive coupling inside the sum group. Its weights are again log-concave and interval-supported. Indeed the Toeplitz matrix $(p_{j-i})_{i,j}$ has every order-two minor nonnegative by log concavity and interval support. Convolution corresponds to multiplying such matrices, so order-two Cauchy–Binet preserves the property (all sums are finite on fixed entries). Adjacent minors give log concavity.
