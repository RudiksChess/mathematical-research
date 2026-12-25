# Exactly one fifth of the six-coefficient targets at modulus 25

Research draft for Rudik Rompich, developed by OpenAI Codex. This is a follow-up to the [higher-order note](branch-higher.md#3-obstructions-at-the-next-two-orders). The uniqueness modulo five has a [Lean proof](../formalizations/branch/Fiber.lean). The rest is a written proof with a [finite certificate](branch_image.py) and [transcript](branch_image.txt), pending independent review.

## Statement

Use the standard family and the coordinates $X=z-1$, $H$, $w_i$, $A$, $B$ from the higher-order note. Work modulo 25 throughout, with unit constant $H$. Fix $r$ branches and budget $c$. Define $J_c=\{3j\bmod5:0\le j\le c\}$.

* For **every** $r,c$, each attainable prefix through degree four has exactly five possible next coefficients. They form one residue class modulo five.
* For **every** $r\ge16$, a prefix through degree four is attainable exactly when $A\in J_c$. A record through degree five is attainable exactly when $A\in J_c$ and $B=0$.
* The number 16 is sharp for each budget. The prefix $3+10X^2+15X^3+7X^4$ has $A=0$ but is impossible with fifteen branches even with all corrections.
* Consequently the attainable fraction of all six-coefficient tuples with unit constant, at $r\ge16$, is $\min(c+1,5)/25$. For $c\ge4$ this gives 39,062,500 out of 195,312,500 tuples. In particular **16 is a lower bound for the universal five-coefficient problem over all admissible moduli**, even when corrections are unlimited. The [global threshold draft](branch-global.md) gives a stronger obstruction at 1225 and a matching upper bound.

All counts also hold in $u$ because the triangular change of variables preserves the leading coefficient of each difference. These results concern the given family of series.

## The sixth coefficient

If two attainable records have the same prefix through degree four, the recurrence for $w_i$ gives equal $w_1,\ldots,w_4$. The equation $B=0$ forces equal $w_5$ modulo 25. Hence $5(f-g)=0\bmod25$ for the two final coefficients. This is the conclusion of the Lean theorem for an enlarged multiplicatively generated family.

Conversely increase the padding $s$ by 25. Through degree five,
$$
 (1+X)^{25}=1+5X^5\pmod{25,X^6}.
$$
This adds $5H$ to the last coefficient without changing any earlier coefficient, the number of branches or the correction count. Since $H$ is a unit, iteration gives five distinct lifts. Changing the last coefficient by $\delta$ changes $B$ by $\delta/H\bmod5$, so these are exactly the solutions of $B=0$ above that prefix.

## The first five coefficients

Remove padding using $L_i=w_i-(-1)^{i-1}w_1$ for $i=2,3,4$. Write the normalized record as $(H,x,y,z')=(H,L_2,L_3,L_4)$. Multiplication multiplies $H$ and adds the remaining entries. These records and $w_1$ determine the prefix because $1,2,3,4$ are units. Padding lets $w_1$ range over all 25 residues independently.

Ordinary donors lie in the kernel
$$
 z'-\phi(H)-4x-3y=0\bmod5,\qquad \phi(H)=(H^4-1)/5\bmod5 .
$$
There are $20\cdot25^2\cdot5=62,500$ records in this kernel. The unpadded donor core has coefficients $\binom{(q-1)/2}{i+1}+\binom{(q+1)/2}{i+1}$ in degree $i$. Its omitted factor $(1+X)^2$ is padding. The coefficients through degree four depend only on $q$ modulo 125 since each factorial involved has at most one factor of five. The odd integers from 9 through 257 prime to five supply one representative of each unit class. In particular $q=251$ gives the identity after normalization.

Start with the identity set $T_0$ and form $T_{r+1}$ by multiplying every record of $T_r$ by each of the 100 normalized donors. Induction gives all ordinary records and no others. The certificate finds $|T_{16}|=62,500$, giving equality with the kernel. The identity extends this to every larger length. Since $A(K)=3$, adding the allowed corrections now gives exactly $A\in J_c$. There are five equally large classes of $A$, so combining the prefix count with the five possible final coefficients proves the asserted fraction.

For the lower bound consider $A=0$ at length fifteen. Then $j=0,5,10,15$ are the only candidates, and five copies of $K$ translate the last three normalized entries by $(10,10,10)$ modulo 25. The union of those four translates of $T_{15}$ contains 62,490 records. The [ten omissions](branch_image.txt) include $(3,15,15,1)$, obtained from the stated prefix with $w_1=0$. The neutral donor and free padding make attainability monotone in length. This excludes every smaller length as well.

## A second check of the eventual image

Donors 253, 257 and 9 give the three rows $(3,21,21),(23,5,2),(15,15,17)$ of normalized additive coordinates. Their determinant is 4 modulo five. Thus counts from 0 through 24 for each donor can set all three additive coordinates. Increasing the first count by multiples of 25 preserves them and cycles the product through four residue classes modulo five because $253\equiv3\bmod5$. This sets $H$ exactly since the kernel equation fixes $\phi(H)$ and the pair $(H\bmod5,\phi(H))$ determines $H$ modulo 25. Indeed $(H+5t)^4\equiv H^4+20tH^3\bmod25$. This gives an alternative upper bound 147 without the length-16 search. The transcript checks all 62,500 choices.

Run the following from the repository root.

    python3 -EB literature/branch_image.py | diff -u literature/branch_image.txt -
