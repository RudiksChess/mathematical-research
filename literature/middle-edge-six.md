# The multiplication table at the linear coefficient

Rudik Rompich · Research draft developed with OpenAI Codex. This argument relies on the written cut identities and an external number-theoretic theorem. It has not been formally verified or independently reviewed.

The [single-coefficient argument](middle-one-coefficient.md) excludes degrees close to zero. Here is a reason to study that boundary separately. At $h=6$ we can count the distinct linear coefficients in one explicit family up to constant factors.

## The family and the claim

In the [window construction](middle-windows.md), take the singleton gap and passive prime 2. For each pair of positive odd $a,b\le R=\lfloor K/10\rfloor$, combine $E_{a,b}((1))$ with $Z_2$ by a single join, then use the common completion on $K$ labels. Call the resulting family $\mathcal F_K$. For sufficiently large $K$ it has identical complete endpoint records and ordinary counts $(1,0,6)$. Indeed before padding it has $a+b+O(1)$ labels, with fixed numbers of double and triple labels. Its length varies by even increments. The two variables affect the endpoint polynomials only through powers of $1+z$, compensated by completion at fixed length.

Put $\delta=1-(1+\log\log 2)/\log 2$ and $G(x)=x^2/((\log x)^\delta(\log\log x)^{3/2})$ for large $x$. We claim
$$
 \#\{[z]C_2(V;z): V\in\mathcal F_K\}\asymp G(K).
$$
Thus these coefficients have exponent two but give a vanishing fraction of $K^2$. This provides a lower bound for the unrestricted extremum at this degree. The matching upper bound here applies only to $\mathcal F_K$.

## Reading the product

Equation (3) of the [classification](middle-classification.md#2-realizing-the-list) gives the order-one leading coefficient $P=(a+2)(a+2b+7)/2+3$ of the modified block, since the triple of the singleton and two new maxima has middle count three. The passive block has order one and leading coefficient two. Joining gives order two and coefficient $2P$. Padding preserves both, and the last triple takes order two to order one with leading multiplier one by the final join formula in the [envelope](middle-envelope.md#3-matching-lower-bounds-with-the-same-witnesses). Thus
$$
 [z]C_2=2XY+6,\qquad X=a+2,\qquad Y=b+(X+5)/2 .
$$
For instance $(a,b)=(1,17+14t)$ and $(5,3+6t)$ give $132+84t$ for every integer $t\ge0$ once $K$ is large enough to include both. Their first reversed difference is at index six by the raw correction. The [direct test](coefficient_attack.txt) uses the same completion at $K=48,t=0$, allowing a larger box than $R$.

## Fitting a multiplication table into the allowed pairs

Write $T(m)$ for the number of distinct products $uv$, $1\le u,v\le m$. [Ford's multiplication-table theorem and estimate (1.1)](https://arxiv.org/pdf/math/0607473#page=1) give $T(m)\asymp G(m)$ and
$$
 H(x,y,2y)\ll \frac{x}{(\log y)^\delta(\log\log y)^{3/2}}
 \quad (3\le y\le\sqrt{x}),
$$
where $H$ counts integers up to $x$ with a divisor in $(y,2y]$. The upper bound follows at once from $X,Y\le 2R$ for large $R$. We detail the lower bound because the factors are dependent and have parity restrictions.

Choose a fixed large integer $J$. All factorizations in this paragraph are inside the $m$ by $m$ table. Products represented by two factors divisible by $2^J$ form a set of size at most $T(\lfloor m/2^J\rfloor)$, at most $T(m)/4$ for $J$ large and then $m$ large. We can also discard all products admitting a representation $uv$ with $1\le u,v\le m$ and $\min(u,v)\le m/2^J$. Factors at most $\sqrt m$ account for at most $m^{3/2}$ products. For each remaining dyadic interval $(w/2,w]$, $w=m/2^j$, $j\ge J$, $w\ge\sqrt m$, count at most $H(mw,w/2,w)\ll 2^{-j}G(m)$ products. The implied constant is uniform since $\log(w/2)\gg\log m$. Increasing $J$ first makes the total discarded for small factors at most $T(m)/4$.

For every surviving product choose a representation $uv$ with $u=2^e u_0$, $u_0$ odd and $0\le e<J$. Both factors exceed $m/2^J$. Let $X=d u_0$ with $d=5$ if $u_0\equiv1\bmod4$ and $d=3$ otherwise. This makes $X\equiv1\bmod4$ and $3\le X\le5m$. Set $Y=2^{J+3}v>8m$. Then $a=X-2$ and $b=Y-(X+5)/2$ are positive odd integers at most $R$ for $m=\lfloor R/2^{J+3}\rfloor$ and large $R$. Finally $XY=d\,2^{J+3-e}uv$. There are at most $2J$ multipliers, so at least $T(m)/(4J)\gg G(K)$ distinct products survive. This proves the claim.

**Open question.** Can every eligible word with $M=0$ and fixed endpoint polynomials at $h=6$ be reduced to finitely many such product forms, or can a different construction recover order $K^2$ at the linear coefficient?
