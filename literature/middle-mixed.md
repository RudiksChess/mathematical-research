# A closed form for endpoints supported on two and three

Research draft for Rudik Rompich, developed by OpenAI Codex. This corollary of the [endpoint classification](middle-classification.md) and the [power-of-two gap estimate](middle-powers-two.md) is pending independent review.

**Corollary.** Let $h=2^a3^b$ be composite, with $a,b\ge0$. Then
$$
 c(h)=b+\min\left\{
     \left\lfloor\frac a4\right\rfloor,
     \left\lfloor\frac{a+b-2}4\right\rfloor
     \right\}.
$$
For $c(h)>0$ the maximum number of distinct middle counts on $K$ labels with $T=1$, $H=h$ and common complete endpoint cut polynomials is
$$
 A_h(K)=K^{2c(h)-1+o(1)}.
$$
If $c(h)=0$, every such word on a sufficiently large alphabet has middle count zero, and $A_h(K)=1$ there.

**Proof.** In any admissible list, at most $b$ entries have gap factor divisible by three. Each remaining factor is a power of two. By the power-of-two gap estimate each such entry uses at least four factors of two and costs at least four units from the budget $a+b-2$. All costs are nonnegative. Thus the number of remaining entries is bounded by both floors in the formula.

Conversely, choose $b$ copies of the singleton gap, giving entries $(3,0)$ of cost zero. Then take as many copies of $32144$ as the smaller floor permits. Each supplies $(16,1)$ of cost four. The total product divides $h$, and the total cost fits the budget. This proves equality. The growth and eventual-zero assertions follow directly from the classification. $\square$

The two constraints can differ. At $h=48=2^4\cdot3$, the singleton entry uses the only factor of three. Although sixteen divides the residual factor, its cost exceeds the total budget three, and $c(48)=1$. At $h=144=2^4\cdot3^2$ the budget is four, so two singleton gaps and one $32144$ realize $c(144)=3$ and the exponent is five.

## Further prime powers

For $p=5$ or $7$ and $s\ge2$, the same argument gives
$$
 c(p^s)=\min\bigl(\lfloor s/2\rfloor,s-2\bigr).
$$
Indeed neither five nor seven is possible as a qualifying gap factor. With $b_i=[z^i]C_3(B)$ the factor is $3b_0+3b_1+b_2$. When $b_0=0$ and $M(B)>0$ the discrepancy bound gives $b_1\ge3$. For $b_0>0$ lengths one and two give $3,6,9$, and lengths at least three have $b_1\ge2$ and $b_2\ge1$. Thus each entry costs at least one and uses at least two copies of $p$. The bounds are attained by repeating the following gaps, whose endpoint and middle counts can be checked by direct splitting.

| Gap $B$ | $T(B)$ | $M(B)$ | $(b_0,b_1,b_2)$ | $H(Bxx)$ |
| --- | ---: | ---: | --- | ---: |
| 21122 | 1 | 1 | (0, 6, 7) | 25 |
| 21333 | 1 | 3 | (6, 8, 7) | 49 |
