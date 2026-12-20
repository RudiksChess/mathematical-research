# A sharp branch threshold for three cut coefficients

**Rudik Rompich** · Research draft for independent review · [Verification script](branch_threshold.py) · [Transcript](branch_threshold.txt)

*Rompich's branch theorem* is a proposed working name. The result below is specific to the stated family. It is not an assertion of independent verification, publication priority or established terminology. OpenAI Codex proposed the classification, developed the arguments, wrote and ran the finite checks, and drafted this note in the course of Rudik Rompich's research project.

The [Lean development](../formalizations/branch/README.md) proves the exact modular classification and the equivalent statement for coefficient triples. It uses a different large-prime argument based on [two fourth moments](branch-referee.md#2-an-elementary-route-by-two-fourth-moments) and seven finite checks via `native_decide`. The interpretation using words remains a written argument. See also the [literature comparison](branch-priority.md) and [higher-order extensions](branch-higher.md).

## 1. A modular problem independent of words

Let $m>1$ with $(m,6)=1$. In the units of $\mathbb Z/m\mathbb Z$ put
$$
 V(x)=(x^2+2-3x^{-2})/48 .
$$
For an integer $c\ge0$ define $R(c)$ to be the least $r$ such that for **every** such $m$, every unit $H$, and every residue $v$, one can choose units $x_1,\ldots,x_r$ and a single integer $0\le j\le\min(c,r)$ satisfying
$$
 \prod_{i=1}^r x_i=H,\qquad \sum_{i=1}^r V(x_i)+2j=v \pmod m. \tag{1}
$$
The variables may repeat. The correction count $j$ must work simultaneously at all prime powers dividing $m$.

**Theorem (sharp threshold).** The least universal lengths are
$$
 R(0)=11,\qquad R(1)=R(2)=8,\qquad R(c)=7\quad(c\ge3).
$$

Both monotonicities are useful. Increasing $c$ preserves every solution. Increasing $r$ does too, by inserting $x=1$ without a correction. We give a computer-assisted proof with finite recurrences specified below.

## 2. Lower bounds from conflicting corrections

For modulus $m$ define $T_0=\{(1,0)\}$ and
$$
 T_{n+1}=\{(hx,s+V(x)):(h,s)\in T_n,\ x\in(\mathbb Z/m\mathbb Z)^\times\}.
$$
Induction gives the exact uncorrected pairs. Test $(H,v-2j)\in T_r$ for $0\le j\le r$. Here are the complete sets of successful corrections.

| $r$ | $m$ | $(H,v)$ | Allowed $j$ before the budget cap |
|---:|---:|---:|---|
| 10 | 25 | (1,10) | 1 through 9 |
| 7 | 25 | (2,11) | 1, 3, 4, 5, 6 |
| 7 | 7 | (3,1) | 0, 2, 3, 4, 5, 6, 7 |
| 6 | 25 | (1,1) | 0, 2, 5 |
| 6 | 7 | (1,5) | 1, 2, 3, 4, 5, 6 |
| 6 | 169 | (1,17) | 0, 1, 3, 4, 6 |

The first row excludes ten with zero corrections. The next two rows combine by the Chinese remainder theorem at $175$. Their intersection starts at three, excluding seven when $c\le2$. The last three rows have empty intersection. In fact the single target
$$
 m=29\,575=25\cdot7\cdot169,\qquad (H,v)=(1,14\,551)
$$
excludes six even if all six corrections are available. Each of the three component targets separately admits a representation. This is precisely why testing the components independently without tracking $j$ would give the wrong result.

For a second calculation the script forms the donor coefficients from binomial sums, lists products and sums on unordered halves and matches complementary pairs. This check does not use the displayed formula for $V$ to compute the summands.

## 3. Regular points and the finite prime checks

At a prime $p\ge5$ call an uncorrected representation **regular** if two entries have different values of $w(x)=x^2+3x^{-2}$. Indeed, scale column $i$ of the Jacobian of the product and sum by $x_i$ and divide the product row by $H$. The column becomes $(1,w(x_i)/24)$ since $xV'(x)=w(x)/24$. Regularity gives rank two.

Fix a correction count. A regular solution modulo $p$ lifts to every desired target modulo $p^a$ agreeing with it modulo $p$. At step $t\ge1$ replace $x_i$ by $x_i+p^t b_i$. Modulo $p^{t+1}$ the change is $p^t$ times the Jacobian applied to $b$. Two independent columns solve for the next two target digits. The denominators stay units, and rank modulo $p$ is unchanged.

For a finite check start at one factor with the triples $(x,V(x),w(x))$. On adjoining $x$ send $(h,s,a)$ to $(hx,s+V(x),a')$ where $a'=a$ if $a=w(x)$ and $a'=\bot$ otherwise. The symbol $\bot$ is absorbing. The states marked $\bot$ are exactly the regular pairs, by induction. The following table lists the missing regular pairs, with $A=\{1,4\}$ and $B=\{2,3\}$.

| $r$ | $p=5$ | $p=7$ |
|---:|---|---|
| 7 | $A\times\{0,4\}\ \cup\ B\times\{1,2\}$ | $\{3,4\}\times\{6\}$ |
| 8 | $A\times\{0,4\}\ \cup\ B\times\{2\}$ | none |
| 11 | none | none |

At $r=7$ there are no missing regular pairs for any of the 27 primes from 11 through 127. The script stores the attainable sums as bits for each product and rank marker, and compares with the literal recurrence at five and seven. An independent loop for 11 through 127 uses the raw cuts, begins with two different slopes and extends by one entry at a time. Once all targets occur, append ones.

## 4. All primes above 127

Use the group $\mathbb F_p^\times\times\mathbb F_p$ and the indicator $f$ of the graph of $V$. For a multiplicative character $\chi$ and $a\in\mathbb F_p$ write the unnormalized transform as
$$
 S(\chi,a)=\sum_{x\ne0}\chi(x)\exp(2\pi i a V(x)/p).
$$
With $a=0$ and $\chi$ nontrivial the sum vanishes. For $a\ne0$ the rational phase has poles of order two at zero and infinity. By [Cochrane and Pinner, equations (1.5)–(1.9)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=2) its mixed sum has modulus at most $4\sqrt p$. Indeed the polynomial part has degree $M=2$ and the unique finite pole contributes $L=2+1=3$. The multiplicative argument $x$ adds no other finite zero or pole. For trivial $\chi$ take the pure additive estimate. Neither pole order is divisible by $p$.

Let $N(H,v)$ count ordered uncorrected seven-tuples. Fourier inversion gives a principal term $(p-1)^6/p$. Parseval gives $\sum_{\chi,a}|S|^2=p(p-1)^2$. Hence
$$
 |N(H,v)-(p-1)^6/p|\le (4\sqrt p)^5(p-1).
$$
A singular tuple has a common $w$ value, so each entry solves $x^4-wx^2+3=0$. There are at most $p\,4^7$ such tuples over all targets. Divide by $p^5$. For $p\ge128$ the main term is at least $(127/128)^6>0.95$, the error at most $1024/p^{3/2}<0.71$, and the singular fraction is bounded by $4^7/p^4<0.01$ on this scale. Every target therefore has a regular representation. Appending ones preserves the two distinct column slopes.

## 5. A single correction count for all prime factors

For eleven branches choose $j=0$. For eight branches consider $j=0,1$. At five the target values $v$ and $v-2$ cannot both be missing in one row of the table, since any two omitted values there differ by one up to sign. Every other prime accepts both.

For seven branches try $j=0,1,2,3$. Modulo five the four candidate values $v-2j$ are distinct, so at most two choices fail. Modulo seven they are also distinct and at most one fails. Every prime above seven accepts all four. Thus one common $j$ remains, even if both small primes divide $m$. Lift with this fixed $j$ at all prime powers, then combine each coordinate by the Chinese remainder theorem. This proves the three upper bounds. Together with Section 2 they establish the formula for $R(c)$.

## 6. Interpretation for the hare and tortoise maps

For the maps of [Defant and Kravitz](https://arxiv.org/abs/1809.09158), write $G=h+du+eu^2+\cdots$ for the weak hare cut series of a word. Its coefficient of $u^i$ sums products of hare fertilities over ordered cuts into $i+1$ possibly empty pieces. We use the [standard construction](../research-notes/fertility-frontiers/round8/construction.md) and [two branch operations](../research-notes/fertility-frontiers/typical-quarter/large/high/words.md) on words positive under both maps with each symbol used at most twice. For $z=(1-u)^{-1}$ and odd $q\ge9$ set
$$
 P_q=\frac{z^2}{z-1}\left(z^{(q-1)/2}+z^{(q+1)/2}-2\right),\qquad K=1+u^2z.
$$
The family consists of $z^{3r+s}K^j\prod_iP_{q_i}$ with $s\ge2$ and $0\le j\le\min(c,r)$. Each branch uses the ordinary operation or its matched version once, and $j$ counts matched choices. Separated joins multiply the series. Tight padding supplies $z^s$.

For unit $h$ define $\mathcal V(G)=(2he-d(d+h))/h^2$. Multiplication adds $\mathcal V$ by direct expansion. One has $\mathcal V(z)=0$, $\mathcal V(K)=2$, and $\mathcal V(P_q)=V(q)$ by the [coefficient calculation](local-branching.md#2-a-curve-obtained-from-one-family-of-words). Each unit modulo $m$ has an odd representative $q\ge9$. The product and invariant therefore give exactly (1). One may choose $s$ in any desired class to set $d$, since each unit of padding adds $h$ to $d$. The triple is recovered by $e=(h^2v+d(d+h))/(2h)$. Thus the six-branch counterexample can also be written as $(h,d,e)=(1,1,22064)\bmod29575$.

This is a statement about modular control in this family. It does not give the minimum over unrestricted words, a prime derivative of prescribed size, or the typical quarter. The underlying arithmetic classification in Sections 1–5 can be checked independently of the word interpretation.

Run from the repository root with Python 3.9 or later.

    python3 -B literature/branch_threshold.py --words | diff -u literature/branch_threshold.txt -

Omit the optional word check to run the arithmetic certificate as a standalone script. The checks verify the finite tables and numerical margins. They do not formalize the analytic argument.
