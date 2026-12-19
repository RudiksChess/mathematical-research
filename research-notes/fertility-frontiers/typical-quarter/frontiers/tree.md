# Unrestricted branching beyond five sixths

**Research draft for Rudik Rompich · 19 December 2026 · prepared with OpenAI Codex**

The [four-fifths argument](../large/upper.md) supplies the structural input. Below I sharpen its inventory for all branching depths, separately bound trees grown from a few fixed seeds, and test a family that reaches the new region. The certificate verifies the numerical inequalities. The underlying tree description and balance bounds remain mathematical proof obligations.

## 1. A new necessary condition

Write $H,T$ for preimage counts under hare and tortoise. The weak cut series $G_Y$ sums products of hare counts over cuts into $k+1$ pieces, allowing empties, at coefficient $u^k$. Write $(h,d,e)$ for its first three coefficients. Consider prefixes $Y$ with each letter used at most twice, $H(Y)T(Y)>0$ and $d=p$ prime. Collect nonzero offsets $e\bmod p$. Let $U_{\le B}(y)$ sum $1/p$ once per distinct pair of a prime $p\le y$ and offset admitting such a witness with $h\le B$.

**Claim.** For some $\eta>0$,
$$
 U_{\le B}(y)\ll (1+\log y) B^{6/5-\eta},\qquad 1\le B\le y.
$$
In particular the contribution of all pairs with **any** witness satisfying $h\le p^{5/6}$ is $O(y^{1-5\eta/6})$ by summing dyadic intervals. If the proposed [transfer target](../transfer.md) $U(y)=y^{1-o(1)}$ holds, the same exponent must survive their deletion. Even assigning arbitrarily many labels to the previous [five-pool construction](../large/five.md) at the same prefix scale $h\asymp X^{0.805}$ cannot reach that target.

### Inputs and changes

Use the notation and deductions of [Sections 1 and 4 of the earlier argument](../large/upper.md). Its spare codes have $d'$ child codes of respective counts $h_i$ and an input $P=z^n C^j\prod G_i$ where $z=(1-u)^{-1}$ and $C=1-u+u^2$. Here $n\ge0$ excludes 1, $d'+\lfloor n/2\rfloor>0$, and $0\le2j\le d'+\lfloor n/2\rfloor$. Outputs are $L(P)$ or $L(CL(P))$ where $L(P)=z(P-P(0))/u$. The second mode requires strict inequality and omits $(d',n)=(0,2)$. Let $A=1-j+\sum_i\alpha_i$ and $\alpha=\min(A,e_*)$, with $e_*=1$ for the first mode at strict inequality and zero otherwise. The cap and the conclusion $0\le\sum_i\alpha_i-j$ at a positive prefix's top forest are the inherited balance estimates.

Increase the saturation value of the rate $\gamma=v/4$ from 16 to 64. The earlier rate proof works verbatim because it proves the inequalities before capping. Explicitly, a rate $r$ means $(1-u)Q'\succeq rQ$ coefficientwise. Rates add for nonnegative series products. Each child satisfies rate $\gamma_i-1$ for $G_i/z$. The input then has rate $m=n-j+\sum_i\gamma_i$, using $zC=1+u^2z$ of rate zero. The shift $(Q-Q(0))/u$ has rate at least $(r+1)/2$ for $r\ge1$ by the coefficient inequality. Together with the second-mode floor justified in the earlier note, this gives

| Mode | New bin $v$ | Lower bound for $H/\prod h_i$ |
|---|---|---|
| First | $\min(256,\lfloor 2(m+3)\rfloor)$ | $f_1(m)=m$ |
| Second | $\min(256,\max(10,\lfloor m+7\rfloor))$ | $f_2(m)=m(m+1)/2$ |

Take $\sigma=11/5,\lambda=37/50$ and weight $w=\lambda^{-\alpha}H^{-\sigma}$. The parent weight is bounded by the charge $w_0=\lambda^{j-1}f_i(m)^{-\sigma}\prod w_i$. The following check proves convergence of the weighted inventory.

### Details of the certificate

[treebound.py](treebound.py) adapts the original catalogue with the new bin cap. [treevector.txt](treevector.txt) supplies a proposed upper bound $x_v$ in units of $10^{-9}$ for each bin sum. The vector was chosen by numerical iteration. Only the subsequent integer check is used in the proof.

1. Start with the finite family $\mathcal F$ returned by the catalogue through $H\le512$. It is closed under children. At each iteration include every possible parent with children in the previous family. This is increasing and exhausts the codes. As in the earlier proof, subtract the fixed rebate $\sum_{T\in\mathcal F_v}(w_0(T)-w(T))$ from each bin's upper sum of charges. Every code in the rebate has its actual child weights present.
2. For this computation we also use that the catalogue covers every code of count below 32. Here is the completeness check. For a fixed multiset of children let $a,b$ be the constant and linear coefficients of their product. A necessary condition is $b+(n-j)a\le512$ because the first count is that quantity and the second is at least as large by the rate bound. For fixed $j$ the least allowed padding before excluding 1 is $\max(0,4j-2d')$. Its difference with $j$ increases once $2j\ge d'$. This explains the entire label loop and its break. Also $b/a-\lfloor d'/2\rfloor$ increases by at least $3/2$ when adding each child, since each has rate at least $5/2$. It is positive for nonempty products and bounds the minimum possible count divided by $a$ from below. Thus the partial-product pruning loses no admissible multiset. A parent costs at least twice each child, so all its children have already been reached in increasing count order. Singling out the last child by insertion order, then choosing the rest in nondecreasing order through that index, enumerates each multiset once, including repetitions. The retained $2+2\lfloor\log_2(512/H)\rfloor$ coefficients suffice because one step drops at most two. The tuples saved for distinct child codes remain separate even when the tuples coincide.
3. Let $p_{2,v}$ be the sum of **squared** weights of codes of count below 32 in bin $v$. Take $c_v=\lambda^{-1}a_v^{-\sigma}$, where $a_{10}=2$ and $a_v=\max(3,\lceil v/2-3\rceil)$ otherwise, using the rate table and integrality. Each weight is at most $c_v\le c_{10}<0.3$. Under the inductive bound on the first moment, the $k$th power sum in bin $v$ for $k\ge2$ is at most
$$
 p_{2,v}c_v^{k-2}+x_v(\lambda^{-1}32^{-\sigma})^{k-1}.
$$
The two terms split off all small counts. For $k=1$ use $x_v$. This tighter control of repetitions and the larger rate cap are important together.
4. Use these power sums $P_{k,v}$ in the multiset recurrence
$$
 d'M_{d',s}=\sum_{k=1}^{d'}\sum_v P_{k,v} M_{d'-k,s-kv},\qquad M_{0,s}=\mathbf1_{s=0}.
$$
It follows from logarithmic differentiation of the generating function $\prod_T(1-w(T)xq^{v(T)})^{-1}$, bounding all coefficients upwards. For $d'<34$ and $-\lfloor d'/2\rfloor\le t=n-j<280$ sum both mode charges into their respective bins. For fixed $t$ the admissible $j$ range from $\max(0,-t)$ through $\lfloor(2d'+t)/3\rfloor$ before exclusions. Multiplying $M_{d',s}$ by the sums of $\lambda^{j-1}$ for each mode is a convolution in $s+4t=4m$. Negative starting indices are shifted back after multiplication.
5. Write $C_*=(\lambda(1-\lambda))^{-1}$. For $t\ge280$ both modes saturate at bin 256. Their combined cost at fixed $m$ is at most $1.001 C_*m^{-\sigma}$ because $(2/(1+m))^\sigma<0.001$. Integration from $279+s/4$ gives the tail in the script. For $d'\ge34$, $m\ge 2d'$ and the sum of inverse powers over successive $m$ is below one per mode. Total multiset mass at arity $d'$ is bounded by the coefficient $M_{d'}$ of $x^{d'}$ in $(1-0.3x)^{-4/0.3}$, using $\sum x_v<4$ and $c_v<0.3$. Its ratio $(4+0.3d')/(d'+1)$ is below $1/2$ from 34 onward. Add $4C_*M_{34}$ to **every** bin since high arity no longer forces immediate saturation.
6. The certificate uses integer scale $10^{16}$, rounding upper weights up and rebate charges down. Integer fifth roots are verified on both sides. Polynomial multiplication packs coefficients into 128-bit slots and checks that the product of the coefficient sums is smaller than the base before multiplying, so no carry can change a coefficient. The [recorded check](treebound.txt) gives minimum initial slack $0.0010673286402289$ and minimum inductive slack $0.0000467022455595$. The strict inequalities persist for $\sigma=11/5-\eta$ with some $\eta>0$ by continuity of the finitely many unrounded tests, retaining $\sigma>2$ and $c_{10}<0.3$.

At the top forest, $h=\prod_i h_i$ and $h^{-\sigma}\le\prod_i w_i$ by balance. There are at most $d'+1$ possible $j$ since $j\le\sum_i\alpha_i\le d'$. For a fixed forest the prime $p$ lies in one class modulo $h$ and determines $n-j$, so there are at most $d'+1$ offsets per hit. On each dyadic prime interval the class has reciprocal mass $O(1/h)$ since $p\ge2h$. Use $1/h\le B^{\sigma-1}\prod_i w_i$ for $h\le B$. The multiset bound is summable even with factor $d'+1$, proving the claim.

## 2. Why branching from two fixed seeds still falls short

Consider a more restricted grammar. Start with the [two seeds](../branching.md) of counts 1099 and 1133. Allow every internal spare code above them with any positive number of children, any permitted $n,j$, and either mode. Thus tight padding is unrestricted, and all nontrivial terminal subtrees are the seeds. Use a top forest as in Section 1. Call the number of single-child internal codes above the seeds $u$. The final fresh maximum used to define an offset is outside this count.

**Claim.** Pairs admitting such a witness with $u\le(\log p)/4000$ contribute $O(y^{0.05173})$ to $U(y)$. This is below the [draft benchmark](../large/review.md) $0.05193$. There is no limit on successive branchings.

Take $\sigma=21/20$, $\lambda=2/3$ and multiply the earlier weight by $\mu^u$ with $\mu=1/1000$. Each seed can use $\alpha=1$ as an upper cap. Its total initial cost, summed over the two choices, is at most
$$
 S=\frac32\frac{71}{100}\left(\frac1{1099}+\frac1{1133}\right)<0.00191,
$$
since $1099(71/100)^{20}>1$. Given a list of $d'\ge1$ children, sum all charges over the parent labels. At fixed $t=n-j$ the geometric cost is at most $1/(\lambda(1-\lambda))=9/2$ per mode. The values of $m$ start at least at two and increase by one, so the first-mode sum is at most $1/2+\int_2^\infty s^{-21/20}\,ds\le20.5$ before the geometric factor. The second-mode sum is at most $\sum_{k\ge2}2/(k(k+1))=1$. Thus the combined cost factor is below 97, with an extra $\mu$ for a single child. Counting ordered lists overestimates the cost of multisets. For $x=0.0046$,
$$
 S+97\left(\mu x+\frac{x^2}{1-x}\right)<0.00442<x.
$$
Induction proves summability. At the top forest, summing $(1+d')x^{d'}$ is harmless. Removing the unary discount costs at most $p^{(\log 1000)/4000}$. The dyadic bound is therefore $O(X^{1/20+(\log 1000)/4000})$, which sums geometrically and has exponent below $0.05173$.

This excludes any strategy using just the two seeds, free tight padding and prolific successive splits with very few unary steps. Additional side atoms with their own spare vertices escape the grammar. A bigger terminal inventory or more unary generations are natural places to seek mass.

## 3. Testing genuine witnesses

[treesample.py](treesample.py) joins the two seeds on descending disjoint alphabets and lifts after each tight shift from 2 through 60. Of the 59 results, 30 have coprime constant and linear coefficients. Pair two distinct such roots with coprime counts, join and test all 59 final shifts. These words use four large leaves. For each unshifted join with coefficients $(h,d,e)$ use $K=2he-d(d+h)$. A shift $r$ sends $d$ to $p=d+rh$ and $e$ to $e'=e+rd+\binom{r+1}2h$. The check uses $2he'\equiv K\bmod p$ and [Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864#page=2) for the bounded primality test.

The [output](treesample.txt) records 373 distinct $(h,K)$, 373 distinct $(h,K,d\bmod h)$ and 22,007 trials, all with $h>p^{5/6}$ by exact integer comparison. There were 938 prime hits with nonzero offsets, each at a **different prime**. The second moment of hit multiplicities is 938. The observed absence of collisions says little about concentrating many different offsets at one prime. The script directly rechecks one word of length 60 at $p=4600699888916251$ and offset $2903403179079987$ by the older word recursion. No minimality of this prefix is asserted.

A further test retains a coprime pair at each generation using the [two-root construction](../audit/distinct.md). It reaches 256 leaves with a 3641-bit product count. The final sample checks 59 shifts and obtains 44 different unit records there. No primality claim is made for this deeper test.

From this directory, run both checks with Python 3.9 or later.

    python3 -B treebound.py | diff -u treebound.txt -
    python3 -B treesample.py | diff -u treesample.txt -

These results leave the typical-quarter conjecture open. A useful next benchmark is a mixed family with genuinely richer terminal inventory that reaches large $h$ and produces many offsets per prime.
