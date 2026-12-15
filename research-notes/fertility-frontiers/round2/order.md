# A finite rearrangement inequality for agreement

Fix a multiset of positive class sizes. For a uniformly chosen word with these multiplicities, the probability of equal outputs under hare and tortoise is maximized by putting the smallest multiplicities on the largest letters. The reverse order minimizes it. The inequalities hold coefficientwise in the **final number of free gaps** for the counts of agreeing words.

Consider two successive steps of the descending insertion rule starting from $f$ free gaps. The first class has size $a$ and the second $b$, where $a\le b$. Use variables $x,y$ for the two sizes and $t$ for the increase of free gaps. Set $A=x/(1-x)$ and $B=y/(1-y)$. For each original free gap the series of extensions is
$$
 G=1+(A+B)t+2ABt^2+AB^2t^3.
$$
Indeed the first class, if used, replaces that gap by two free gaps. The second class may occupy either or both. Different original gaps are independent. The number of extensions gaining $h$ free gaps is therefore $[x^ay^bt^h]G^f$.

Expand $G^f$ first in $A,B,t$. For every fixed $h$ the resulting polynomial is a nonnegative combination of
$$
 (A+B)^i (AB)^j B^l,\qquad i+2j+l=h,
$$
where $l$ counts uses of the final term. For $u<v$ the coefficient of $A^u B^v$ in each such polynomial is at least that of $A^v B^u$. When $u+v=h$, these are $\binom{i}{u-j}$ and $\binom{i}{v-j}$, with out-of-range coefficients zero. The two lower indices sum to $i+l\ge i$, so the smaller index is at least as close to $i/2$ as the larger one.

Converting back to $x,y$ preserves the inequality. Write $M(a,u)=[x^a]A^u=\binom{a-1}{u-1}$ for $a,u\ge1$, with $M(a,0)=0$ for $a>0$. If $a\le b$ and $u<v$, then
$$
 M(a,u)M(b,v)-M(a,v)M(b,u)\ge0,
$$
because $M(a,v)/M(a,u)$ is increasing in $a$ where defined, by the falling factorial formula. Zero cases follow directly. Pairing swapped monomials in the expansion now shows
$$
 [x^ay^bt^h]G^f\ge [x^by^at^h]G^f.
$$
Thus putting the smaller class first increases the extension count at each resulting free-gap value. Every later step is a linear map with nonnegative coefficients. Iterating adjacent interchanges proves the count inequalities. The multinomial denominator is invariant under rearrangement.

For unequal sizes the total inequality is strict. At $h=3$ the term $fAB^2$ contributes difference $f(b-a)$ and the remaining terms are symmetric. Every later class can always be inserted using one free gap, preserving strictness somewhere. Therefore up to ties, the two extremal orders are unique.
