# Conditioning on the previous two lifts

**Rudik Rompich · proposed improvement for review**

Use the hypotheses, records and starting estimates of [the input audit](inputs.md). For the fixed-order projection it suffices to use the [discrete proof](../discrete.md) in its strict range, or the [quantitative variant](projection.md). The proposal here is
$$
 U(2y)-U(y)\ge y^{0.05008}
$$
for all sufficiently large real $y$, hence by [the transfer](../transfer.md) a typical coefficient $1/80=0.0125$. The arithmetic is checked in [schedule.py](schedule.py). This deduction inherits the starting records and analytic dependencies of the lower-bound draft. It has no independent verification.

## 1. Two measurements known to the output

Use base two for bit budgets. Fix an order $k\ge3$. At step $k$ the input is a representative of a normalized order-$k$ record. The current operation is an ordinary lift with centered shift $M\le S<2M$. Suppose every input descends by two ordinary lifts from an order-$(k+2)$ record. Use centered shift ranges $[T,2T)$ then $[R,2R)$ for these preceding lifts. Assume
$$
 T\to\infty,\quad T=o(R),\quad R^{k-1}=o(M^{k-2}),
$$
and that the order-$(k+2)$ representatives have degree $o(T)$. Retain one history per representative. All three shift lengths are exponential in $L$ at fixed order.

With $X_i$ the centered input moments as in [the shift lemma](../shifts.md#2-a-many-shift-entropy-bound), put $b=X_0$ and $V=X_2/b-(X_1/b)^2$. Bin the input by
$$
 C(X)=\left(\left\lfloor R\ln b\right\rfloor,
             \left\lfloor V/R\right\rfloor\right).
$$
The natural logarithm here controls relative error. The bin is chosen before the new shift. For fixed $S$ and exact output record $Y_S$, all possible inputs lie on a line of direction $(1,-S,\ldots,(-S)^k)$. Since the input has support width $O(R)$ and centered mean in $[0,1)$, $|X_i|\ll_k bR^i$. For two inputs on that line
$$
 |b-b'|/\max(b,b')\ll_k(R/M)^k=o(1/R),
$$
by comparing the last coordinate. Thus $b'/b\to1$, and for $i=1,2$,
$$
 |X_i/b-X_i'/b'|\ll_k R^i(R/M)^{k-i}.
$$
At $i=2$ this is $o(R)$ by the degree margin. At $i=1$ it is $o(1)$. Consequently the two bin indices each range over at most two integers for fixed $S,Y_S$. In bits,
$$
 H(C\mid S,Y_S)\le2. \tag{1}
$$
This conclusion does not require each bin to be equally populated.

## 2. Bounding each bin by the number of grandparents

Fix a single order-$(k+2)$ representative with count $b_0$. Let $t$ and $s$ denote the successive means after padding, before each of the two previous lifts. Their integer parts are the respective centered shifts. Thus $t\in[T,2T)$, $s\in[R,2R)$ and $b=b_0ts$. Write $V_1(t)$ and $C_1(t)$ for variance and third central moment after the first lift. Centering by an integer translation leaves both unchanged. The [ordinary variance formula](../../round12/inverse.md#proof) gives
$$
 V=\frac{s^2-1}{12}+F(t,s),\qquad
 F(t,s)=\frac{V_1(t)}2+\frac{C_1(t)}{3s}
                  -\frac{V_1(t)^2}{4s^2}. \tag{2}
$$

The crucial estimate is a Lipschitz bound for the correction in both log parameters,
$$
 |t\partial_t F|+|s\partial_s F|\ll T^2 . \tag{3}
$$
To justify it even though the actual shifts are integral, let $Z$ be the grandparent exponent sampled with multiplicity and centered by its real mean. Then $|Z|=o(T)$. The padded exponent is $t+Z$. A monomial of integer exponent $j$ lifts to the sum of the monomials at exponents $2,\ldots,j+1$. For $a=1,2,3$ let $P_a(j)=\sum_{i=2}^{j+1} i^a$ denote the polynomial of degree $a+1$ defined by these sums. The raw moments after the first lift extend to $\mathbb E P_a(t+Z)/t$. They and their log derivatives are $O(T^a)$ throughout the real interval. Passing to central moments preserves these bounds by the product rule. Substitution in (2) proves (3) with a uniform constant. Treating $s$ as an independent parameter avoids differentiating any floor.

Now suppose two histories from this grandparent are in the same bin. Let $x=|\ln(s/s')|$, $z=|\ln(t/t')|$. The mass bin gives $z\le x+1/R$, and the variance bin gives $|V-V'|\le R$. Since $|s^2-s'^2|\ge2R^2x$, equations (2) and (3) yield
$$
 R^2 x/6\le R+O(T^2)(x+z)
             \le R+O(T^2)(2x+1/R).
$$
As $T=o(R)$ this forces $x,z=O(1/R)$. Thus $|s-s'|=O(1)$ and $|t-t'|=O(T/R)=o(1)$. For a fixed grandparent the fractional part of $t$ is fixed, hence $t=t'$ eventually. There are only $O(1)$ possibilities for the second shift. It follows that **each bin contains at most a constant times the number of order-$(k+2)$ representatives**.

## 3. Entropy across bins

If that number is at most $2^{u_{k+2}L}$, take $v_k$ satisfying $m_k v_k>u_{k+2}$ where $m_k=k(k+1)/4$. Within each nonempty bin apply the projection proof at one fixed exponent strictly between $u_{k+2}$ and $m_kv_k$, absorbing the constant. Retain at least half the inputs of every bin. Take the uniform law on all retained inputs and then sample the prescribed legal shift conditionally within its bin. Different bins may use different auxiliary primes. The original centered shift range $M=\lceil2^{v_kL}\rceil$ is common. The entropy errors are uniform over bins, since any violating sequence of single bins would contradict the projection estimate with the same fixed parameters and uniform size hypotheses.

Writing $H$ for entropy in bits,
$$
 H(S\mid X)\ge v_kL-o(L),\quad
 H(X\mid S,Y_S)\le H(C\mid S,Y_S)+H(X\mid C,S,Y_S)=o(L)
$$
by (1). Consequently the same $v_k L-o(L)$ increase in log cardinality is available as in [Section 6](../lower-new.md#6-projection-with-no-exponential-loss-all-the-way-to-order-two). The [position lemma](../shifts.md#1-position-before-mass) still costs at most one further bit. The only change is that the entropy condition uses $u_{k+2}$ in place of $u_k$. We must still pay for the degree margin.

## 4. A finite schedule

Use [the input audit](inputs.md#1-a-shorter-route-with-fixed-constants) with $K=2^{240}$, $\eta=1.001$, $\epsilon=10^{-5}$ and $\sigma=57/40$. Follow its original recurrence from $K$ through step $N+1$ where $N=200$. Write $u_i$ for its actual log cardinality caps per $L$ and $v_i$ for its shift exponents until that point. For $i=N,N+1,N+2$ the caps satisfy
$$
 u_i\le B_i=\frac{1+3072\cdot2^{-40}}{1-4\eta/(i+1)} .
$$
Indeed $\sum_{j>i}4\eta/(j(j+1))=4\eta/(i+1)$ bounds the product by the reciprocal denominator, and all additive terms before product amplification sum to at most $3072\cdot2^{-40}$. Set $w_{N+1}=4\eta B_{N+1}/((N+1)(N+2))+2^{-30}/(N+1)$, an upper bound for $v_{N+1}$. For $k=N,\ldots,3$ use
$$
 v_k=w_k=\eta\max\left(\frac{B_{k+2}}{m_k},\frac{k-1}{k-2}w_{k+1}\right),
 \qquad B_{k-1}=B_k+w_k .
$$
All ratios and entropy thresholds are strict. Thus the successive shifts furnish the three scale hypotheses in Section 1. The degree after an ordinary lift is $O(2^{v_kL})$, so the grandparent degree hypothesis holds too. Thin after each step to the cap $B_{k-1}$ if necessary. At most $O(1)$ bits of the promised increase are lost by this thinning, since the input was already capped at $B_k$ and $B_{k-1}=B_k+v_k$.

The [rational calculation](schedule.txt) gives
$$
 1/\sigma+\epsilon+B_2-1 < A=2.825.
$$
The same bound holds for log degree per $L$ by the final shift. For reciprocal mass subtract the **actual** count increment from the **actual** log cardinality gain. The latter is at least $\sum_{k=3}^K v_k L-o(L)$ and the former at most $\sum_{k=3}^K v_k L+O_K(1)$. No slack of the artificial caps is subtracted from the gain. Thus the log mass per $L$ exceeds $s=0.298$ eventually, since $1-1/\sigma-2\epsilon>s$.

Take $y=2^{5.95L}$. We have $2A+s=5.948<5.95$, so the [prime placement and relative duplicate calculation](../lower-new.md#6-projection-with-no-exponential-loss-all-the-way-to-order-two) applies. The exponent $0.05008$ lies strictly between $4/80$ and $s/5.95$. This yields the proposed claim with all the same qualifications as in the input audit.
