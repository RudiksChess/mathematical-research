# A prefix obstruction through four fifths

**Rudik Rompich · proof draft for review**

Take the prime offsets of [the transfer](../transfer.md), with witness $V=Yv$, $v$ a fresh maximum, $H(Y)T(Y)>0$, and $p=H(V)=D(Y)$. Write $b=H(Y)$. For every pair $(p,a)$ with $p\le y$ and **some** witness satisfying $b\le B$, count $1/p$ once in $U_{\le B}(y)$.

**Proposed bound.** For some absolute $\eta>0$,
$$
 U_{\le B}(y)\ll (1+\log y) B^{5/4-\eta}
 \qquad(1\le B\le y).
$$
With the moving cutoff $b\le p^\beta$ the bound becomes $O_\beta(y^{\beta(5/4-\eta)})$ for each fixed $0<\beta\le4/5$. There is no restriction on branching. Consequently if $U(y)=y^{1-o(1)}$, the same exponent survives deleting every offset with **any** such witness. The remaining offsets need $b>p^{4/5}$ in **every** witness. This leaves the region $p^{4/5}< b\le p/2$ open.

The [count-two estimate](../audit/sharp.md) got to three fifths by tracking one exceptional child type. We keep a lower bound on growth across **all** coefficients, carry the tortoise balance through the count, and replace a finite set of worst-case estimates by exact costs. A [standard-library integer certificate](upper.py) verifies the resulting inequalities.

## 1. Two parameters of a spare code

Use the [compressed hare codes](../upper-new.md#1-encoding-a-spare-vertex). Write $G$ for a weak cut series and $H,D,E,F$ for its first four coefficients. Put $z=(1-u)^{-1}$, $C=1-u+u^2$, $K=zC=1+u^2z$, $S(A)=(A-A(0))/u$, $L=zS$. A spare code consists of a multiset of $d$ child codes, the label $n,j$ and a mode. Its input is
$$
 P=z^n C^j\prod G_i,\quad
 n=0\text{ or } n\ge2,\quad d+\lfloor n/2\rfloor\ge1,
 \qquad 0\le2j\le d+\lfloor n/2\rfloor.
$$
The output is $L(P)$ or $L(C L(P))$. The latter needs strict inequality and we omit it at $d=0,n=2$ by $L(C L(z^2))=L(z^3)$. With strict inequality $P$ itself is a positive-word series for hare. Indeed write $n$ using $\lfloor n/2\rfloor$ summands two or three, giving constant leaves, and assemble these and the child outputs by $j$ full ternary joins and enough binary joins to leave one block. At equality use one fewer ternary join, leaving two blocks for type $(2,2)$. This inductively realizes all outputs using separated descending alphabets. Tortoise positivity is needed only for the actual witnesses.

Set $A=1-j+\sum_i\alpha_i$ and $\alpha=\min(A,e)$, with $e=1$ for a first mode with strict inequality, zero otherwise. By the [balance argument](../upper-new.md#2-a-correction-for-ternary-joins), $\alpha$ bounds from above the balance minus the number of contained tortoise lifts. Indeed a spare loses at most one lift, and a doubled spare loses none, by the [interval lemma](../../round8/upper.md#2-comparing-the-two-trees). Binary joins add zero and ternary joins subtract one. At $(2,2)$ the extra $C$ accounts for the missing unit of balance. The omitted mode is replaced with a larger cap. This proves the bound recursively.

For the second parameter, say that a nonnegative series $Q$ has rate $r$ when
$$
 (1-u)Q'\succeq rQ
$$
coefficientwise. Rates add on multiplication. The rates of $z,K$ can be taken as one and zero. For $r\ge1$, $S(Q)$ has rate $(r+1)/2$. Indeed its coefficient at index $k$ satisfies the rate inequality with parameter
$$
 (k+1)\frac{k+1+r}{k+2}-k=1+(r-1)\frac{k+1}{k+2}.
$$

The code stores a bin $v\in\{10,\ldots,64\}$ and $\gamma=v/4$, such that $G/z$ has rate $\gamma-1$. Given child bins put
$$
 m=n-j+\sum_i\gamma_i,\qquad
 P=z^{n-j+d}K^j\prod (G_i/z).
$$
The exponent of $z$ is nonnegative. Thus $P$ has rate $m$, with $m\ge 2d+3n/4$ and $m\ge2$ (check $d=0,n=2$ directly). Put $h=H(G)$, meaning the constant coefficient of the output. The following assignments preserve the rate claim and bound $h$ from below by $h_0=f(m)\prod_i h_i$.

| Mode | $v$ | $f(m)$ |
| --- | --- | --- |
| First | $\min(64,\lfloor 2(m+3)\rfloor)$ | $m$ |
| Second | $\min(64,\max(10,\lfloor m+7\rfloor))$ | $m(m+1)/2$ |

Indeed the constants are $D(P)$ and $E(P)$, bounded using the rate at indices zero and one. After removing $z$ the outputs are $S(P)$ and $S(K S(P))$, so one or two shifts give the tabulated rates before rounding down and capping. To justify the floor of ten in the second mode, $m\ge5/2$ there (the exceptional label was omitted). At $k\ge1$ the second shift gives at least $1+((m-1)/2)(2/3)\ge3/2$. At $k=0$ the required bound follows from $D(P)+F(P)\ge2E(P)$, by the [nonempty cut expansion](../audit/capacity.md#1-a-uniform-estimate-on-all-spare-codes). Indeed the linear coefficient of $S(K S(P))$ is $D(P)+F(P)$.

## 2. A convergent weighted sum

Fix $\lambda=18/25$, $\sigma=9/4$ and assign each code weight
$$
 w=\lambda^{-\alpha} h^{-\sigma}.
$$
We prove that the sum in bin $v$ is bounded by $x_v$, given by the vector `target` in [upper.py](upper.py) divided by $10^6$. Its sum is $2.873103$. In particular this is a weighted estimate, with no assertion that the full unweighted code inventory converges at this exponent.

Start with a finite family $\mathcal F$ closed under taking children. At each step take all codes with children in the preceding family, including the empty multiset. These families increase and exhaust all finite codes. The elementary upper charge at each parent is
$$
 w_0=\lambda^{-A}h_0^{-\sigma}
     =\lambda^{j-1}f(m)^{-\sigma}\prod_i w_i\ge w.
$$
At **every** step after the initial family, subtract from the summed upper charges in each bin the fixed rebate
$$
 R_v=\sum_{T\in\mathcal F,\ v(T)=v}(w_0(T)-w(T)).
$$
This works because every member of $\mathcal F$ occurs in the new family, and its children have their actual weights in the charge before majorization.

Here are the bounds used for the sum of charges. Each code in bin $v$ has weight at most
$$
 c_v=\lambda^{-1}a_v^{-\sigma},\qquad
 a_{10}=2,\qquad a_v=\max(3,\lceil v/2-3\rceil)\quad(v>10).
$$
This follows from the table and integrality. Only the first lift at $d=0,n=2$ has count two. In particular $c_v<0.3$. Assuming the bin sums at the preceding step are bounded by $x_v$, the sums of $k$th powers are at most $x_v c_v^{k-1}$. The sum of weight products over multisets of size $d$ and total bin index $s$ is bounded by $M_{d,s}$ defined by $M_{0,0}=1$ and
$$
 dM_{d,s}=\sum_{k=1}^d\sum_{v=10}^{64}
 x_v c_v^{k-1}M_{d-k,s-kv},
$$
with out-of-range entries zero. This follows by logarithmic differentiation in $t$ of $\prod_T(1-w(T)t q^{v(T)})^{-1}$, first on finite subsets, then by monotonicity.

For $d<36$ sum over $t=n-j$ from $-\lfloor d/2\rfloor$ to $71$. For each $t$ the possible $j$ run from $\max(0,-t)$ through $\lfloor(2d+t)/3\rfloor$, still subject to the exclusions of Section 1. This range comes from $4j\le 2d+n$. For each mode and $s$ add
$$
 M_{d,s}\, f(s/4+t)^{-\sigma}\sum_{j\ \mathrm{allowed}}\lambda^{j-1}
$$
to the output bin in the table. Bound the rest as follows, with $C_*=1/(\lambda(1-\lambda))$.

* For $d<36,t\ge72$ both modes have bin 64. In each mode the sum over $j$ is at most $C_*$. The second cost relative to the first is at most $(2/73)^2<0.001$. Integration of a decreasing function gives total at most $1.001 C_*\sum_{d<36,s}M_{d,s}(71+s/4)^{1-\sigma}/(\sigma-1)$.
* For $d\ge36$ both modes again have bin 64. At fixed $d,s$ the $m$ values start at least at $2d$ and increase in unit steps. Their inverse powers sum to at most one. Both modes together therefore cost at most $2 C_*$ times the multiset sum. The size-$d$ sum is at most $M_d=[t^d](1-0.3t)^{-10}$ by the same power-sum argument with total weight three. Its successive ratio $(3+0.3d)/(d+1)$ is below one half from $36$ onward. Add at most $4 C_*M_{36}$.

## 3. Reproducing the inequalities

Run `python3 large/upper.py` from the typical-quarter directory. The [output](upper.txt) is in units of $10^{-16}$. The minimum slack over the 55 bins exceeds $0.0004$ for the initial family and $0.000039$ for the induction after the rebate.

* The routine `catalogue` constructs $\mathcal F$ with cutoff $h\le512$. Only distinctness and closure under children are needed. For nonempty multisets it singles out the last child in insertion order, then chooses the remaining children in nondecreasing order up to and including that child. Repetitions are allowed. A child with count $h$ needs at most $2+2\lfloor\log_2(512/h)\rfloor$ coefficients, since a parent costs at least twice its count and loses at most two coefficients. Multiplication, multiplication by $C$ and prefix summation implement the exact cut identities. All pruning can only reduce the rebate family. Each retained child was already entered, and distinct codes with the same data are counted with multiplicity. There are 150349 codes. The stored surrogate count is $32h_0$.
* `power` takes the floor of $10^{16}\lambda^a q^{-r/4}$, $r=9$ or $5$, by flooring its rational fourth power and taking two integer square roots. Adding one gives an upper bound. For a rebate use a lower bound on the charge and an upper bound on the actual weight. The multiset recurrence and cost sums round upward by integer division. Both tails use rational arithmetic or the same directed powers. The certificate checks finite inequalities. The combinatorial argument still requires mathematical review.

The strict slack extends the induction to $\sigma=9/4-\eta$ for some $\eta>0$. Indeed all finite expressions, including the exact rebate and the first tail estimate, are continuous near $9/4$ before directed rounding. The tail comparisons and $c_v<0.3$ remain valid nearby with $\sigma>2$. Passing to the increasing union proves convergence.

## 4. From the weighted inventory to prime offsets

At the first spare vertices of $Y$ write $G_Y=z^n C^j\prod_{i=1}^d G_i$. The balance minus contained lifts at $Y$ is zero, since $T(Y)>0$. Applying the balance inequality through the full joins gives
$$
 0\le\sum_i\alpha_i-j,\qquad 0\le j\le d,\qquad
 b^{-\sigma}\le\prod_i w_i,\quad b=\prod_i h_i .
$$
Thus the weight tilt is harmless at the top even when individual child balances are negative. Moreover $\sum_{\rm multisets}(1+d)\prod_i w_i<\infty$ by the bound $M_d$ above.

Now $p=b(n-j)+\sum_i(b/h_i)D_i\ge2b$ by weak cuts. For a fixed multiset, $p$ lies in one class modulo $b$, and determines $n-j$. The $d+1$ possible $j$ yield at most $d+1$ offsets since each resulting series determines the offset. In a dyadic prime interval the total reciprocal weight in this class is $O(1/b)$ even counting integers. For $b\le B$ use $1/b\le B^{\sigma-1}\prod_i w_i$ and sum. Summation over dyadic intervals gives the claimed bound, or a geometric series for a moving cutoff.
