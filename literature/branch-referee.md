# Stress test of the branch thresholds and a squarefree refinement

Internal audit by a separate Codex agent. The [classification draft](branch-threshold.md) survives the checks below. The [independent script](branch_referee.py) imports no code from the draft. It reproduces the obstruction choices and the upper bounds using different reductions. This is an internal mathematical check. External refereeing and novelty review remain separate.

## 1. Possible points of failure

* **A shared integer.** Choosing a separate correction count at every prime would lose the six-branch obstruction. The proof chooses a common count *before* lifting, which is enough. A single set of positions of that size may be marked because each correction contributes exactly 2, regardless of the donor.
* **Singular tuples.** The absence of a regular solution does not imply absence of a solution. The lower bounds must count singular solutions as well. For $m=p^2$ enumerate sorted tuples of representatives $1,\ldots,(p-1)/2$ modulo $p$. Signs have no effect on $V$ or $w$. Discard tuples whose product is not $\pm H\bmod p$, then fix the sign of the product to agree with $H$. Write $P,S$ for this product and sum mod $p^2$. The lifts multiply each variable by $1+pz_i$. The prescribed product requires $p\sum z_i=H/P-1\bmod p^2$. If all slopes are equal to $w\bmod p$, the only lifted sum is $S+(H/P-1)w/24$. Otherwise every next digit is possible by the rank-two calculation. This argument covers all sign choices because the product sign is fixed and the sum unchanged. At the hardest obstruction, $13^2$, there are just $\binom{11}{6}=462$ sorted tuples to inspect. The [transcript](branch_referee.txt) matches all six obstruction rows.
* **Regularity at larger primes.** For $p=11,13$ the script verifies every sum at fixed product 2 with six factors and at least two distinct slopes. A seventh factor sets the product. For $17\le p<223$ it enumerates regular triples of product one. Their sums fill a set $A$ with $2|A|>p$ at every tested prime. Thus $A$ intersects $t-A$ for each $t$, so two triples followed by the product-setting factor suffice. Checks at 5 and 7 use sorted signless multisets. [Finite.lean](../formalizations/branch/Finite.lean) verifies finite coverage by a different search with native decision.
* **Source of the analytic estimate.** [Cochrane and Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=3) applies with $M=2,L=3$. The argument $x$ cannot be a constant times a nontrivial power because its valuation at zero is one. For the trivial multiplicative character set the argument to 1. The pole at zero already excludes that point. The resulting bound $4\sqrt p$ and the Parseval factor in the draft are consistent. Section 2 provides an alternative without that estimate.
* **Realization.** The [word transformations](../research-notes/fertility-frontiers/typical-quarter/large/high/words.md) require a fresh last maximum above a prefix positive under both maps. Padding $12$ by $(q-5)/2\ge2$ before appending that maximum satisfies the requirement. In the matched case the three positive blocks are the leading maximum, the donor and the new minimum. A positive factor crossing the first boundary would either end below its maximum or contain separated maximal letters. The two final maxima therefore contribute the two partition terms from the cited derivation, with ratio $1+u^2z$ to the ordinary construction. Positivity for tortoise uses the prefix separately. No unit representative is excluded since $m$ is odd and $q$ can increase by multiples of $m$. The normalized sum is twice the quadratic coefficient of the formal logarithm after $u=1-e^{-t}$ and division by $h$. For $P_q$ the exponents of $z$ are $2$ through $(q+1)/2$ and $2$ through $(q+3)/2$, both inclusive with overlaps counted twice. Their variance is $(q^2+2-3/q^2)/48$. Hence the modular reduction uses exactly the stated invariant. This reasoning does not extend the lower bounds to arbitrary words.

## 2. An elementary route by two fourth moments

Use $\psi(t)=\exp(2\pi i t/p)$ on $\mathbb F_p$, $n=p-1$ and $S(\chi,a)$ as in the draft. All counts below are ordered, with multiplicities in the domain of each parametrization. The energy of a map is the number of quadruples giving equal sums of two images.

**First moment calculation.** For $a\ne0$, after removing a constant phase the sum is
$$
 T(b,c)=\sum_{x\ne0}\chi(x)\psi(bx^2+cx^{-2}),
 \qquad b=a/48,\quad c=-3b.
$$
Over *all* $b,c$, additive orthogonality and the triangle inequality bound $\sum |T|^4$ by $p^2$ times the energy of $x\mapsto (x^2,x^{-2})$. For $u=x^2,v=y^2$, if $u+v\ne0$ then $u^{-1}+v^{-1}$ fixes $uv$ once $u+v$ is fixed. There are at most two orderings and four sign choices, or eight possible second pairs. When $u+v=0$, there are at most $2n$ ordered pairs in the entire exceptional fiber. The energy is therefore at most $8n^2+(2n)^2=12n^2$. Substitution by a unit preserves $|T|$ on $(bt^2,ct^{-2})$. There are $n/2$ distinct points in this orbit. Hence
$$
 |S(\chi,a)|^4\le24p^2 n
$$
for all nonprincipal characters, since for $a=0$ those sums vanish.

**Second moment calculation.** On the product-sum group, the graph $x\mapsto(x,V(x))$ has energy at most $6n^2$. For a fixed pair product $h$,
$$
 48(V(x)+V(h/x))=4+(1-3/h^2)(x^2+h^2/x^2).
$$
Unless $h^2=3$, the sum leaves at most four choices of $x$. At most two exceptional products contribute at most $n^2$ each. The average of $|S|^4$ over characters equals this energy by orthogonality. Removing the principal term $n^4/(pn)$ leaves at most $(5+1/p)n^2$ with the original normalization.

By inversion, if $N_r$ counts all ordered representations at any fixed target without corrections, then for $r\ge4$,
$$
 \left|N_r-\frac{n^{r-1}}p\right|
 \le(5+1/p)n^2(24p^2n)^{(r-4)/4}.
$$
At $r=7$, divide by $p^5$. For $p\ge223$ the main term exceeds $0.97$, the error is bounded by $(5+1/p)(24/p)^{3/4}<0.95$ and all singular tuples together contribute at most $4^7/p^4<0.01$ on this scale. These rational comparisons after clearing roots are in the script. This gives a regular solution everywhere. Along with Section 1, this yields the original $11,8,8,7$ classification using only finite group orthogonality and elementary estimates.

## 3. Squarefree variant

**Proposed refinement.** In the same problem restrict $m$ to be squarefree and coprime to six. The least uniform branch count is $9,8,7,6$ at budgets $0,1,2,\ge3$, respectively.

For six branches the preceding estimate divided by $p^4$ gives main term $(1-1/p)^5>0.99$ and error at most $(5+1/p)\sqrt{24/p}<0.99$ for $p\ge625$. No rank condition is needed. At $11,13$ all product and sum targets occur by the unordered enumeration. For every prime $17\le p<625$ the script checks for each product $H$ up to sign that more than half the sums are attained by triples of product $H$. It suffices to try $1\le x\le6$, $x\le y\le(p-1)/2$ and $z=H/(xy)$. Changing the sign of $z$ handles the opposite product. Adding the sums at products $1$ and $H$ covers all residues by intersection. Thus every prime above seven admits all uncorrected pairs with six or more branches.

For the remaining primes enumerate all signless sorted tuples and restore the two product signs. The maximum numbers of missing sums at a single product are as follows.

| Branches | Modulo 5 | Modulo 7 |
|---:|---:|---:|
| 6 | 2 | 1 |
| 7 | 1 | 1 |
| 8 | 1 | 0 |
| 9 | 0 | 0 |

Trying corrections from zero to the budget capped at three gives more choices than the total omissions in each applicable row. The Chinese remainder theorem gives the upper bounds.

To exclude smaller counts, prescribe the following pairs locally. The script checks every allowed $j$ via the same signless enumeration.

| Branches | Local targets $(p,H,v)$ | Consequence |
|---:|---|---|
| 8 | $(5,2,2)$ | zero fails |
| 7 | $(5,1,1),(7,3,6)$ | neither zero nor one works simultaneously |
| 6 | $(5,2,1),(7,1,0)$ | none through two works simultaneously |
| 5 | $(5,1,3),(7,1,0),(11,1,2)$ | no shared choice even through five |

This identifies an actual cost of passing from squarefree moduli to general moduli. The squarefree refinement is a written proof candidate with a reproducible finite component. It has not been independently refereed or formalized here.

Run from the repository root using Python 3.9 or later.

    python3 -B literature/branch_referee.py | diff -u literature/branch_referee.txt -
