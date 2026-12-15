# Sixth-root bound with multiplicities at least three

**Proposed theorem.** For every fixed $k\ge3$, every positive integer $f$ is a hare fertility of a $k$-uniform word of length $O_k(f^{1/6})$. This argument requires independent checking. It uses the cut series of [the square-root note](../SHORT_HARE.md) and the interval-product lemma of [the fourth-root note](FOURTH.md).

## A third-order correction

For a word $W$ prepend three fresh letters in descending order above all old letters, obtaining $Y$ with $G_Y=t^3 z^3 G_W$. Append three copies of a fresh maximum $m$. Classifying the last nonempty piece by whether it contains three, two or one copies of $m$ gives
$$
G_{Ymmm}=z G_Y/t^3 + tz G_{Ym}+tz G_{Ymm}.
$$
Here $H(Um^3)=C_3(U)$ by splitting the hare input at all three maxima. The first three coefficients of $G_Y$ vanish, and pieces containing only one or two final maxima must be those maxima alone. Thus
$$
G_{Ymmm}=z^4(1+t^2z+t^3z+t^4z^2)G_W.
$$
Relative to the ordinary correction with an extra factor $z$, this adds one to the cubic coefficient of the multiplier and preserves lower coefficients.

## Encoding the three residues

Choose a prime $q$ between $f^{1/6}/(2K)$ and $f^{1/6}/K$ by Bertrand's postulate, with $K=10^5$, for sufficiently large $f$. Choose $a,b$ as in FOURTH.md with $ab\equiv f\pmod q$, taking $0,1$ for a zero residue. Use the three control words from that note with digits $a,b,1$. Their cut series multiply by joining twice. Write $Q,D,E,F$ for coefficients zero through three of the product. The formulas there give
$$
Q=q^3,\quad D=q^2\delta,\quad E=q\epsilon,\quad F\equiv f\pmod q,
$$
where $\delta\equiv a+b+1$ and $\epsilon\equiv ab+a+b$ modulo $q$. Both must be nonzero. The first is positive and below $q$. For the second, in case $f\not\equiv0$, exclude at most two pairs with $a+b\equiv-f$ from the asymptotically $q/9$ choices. For the zero residue both conditions hold directly.

Also $0\le D/Q\le 3q$, $0\le E/Q\le 6q^2$, $0\le F/Q\le 20q^3$. Indeed each individual series has coefficients bounded by $q,q^2,q^3,2q^4$ through degree three for $q\ge5$, by expanding $z^q(1+t^2 z)^a$ through degree four before lifting. Multiplication gives the displayed bounds.

## Three lifts

Write $T(x)=x(x+1)/2$, $U(x)=T(x)+x$, $R(x)=\binom{x+2}3+2T(x)+2x$. Let
$$
M(v)=F+(v+2)E+(T(v)+2v+2)D+R(v)Q .
$$
Choose nonnegative integers $B,C,d$ with $v=B+C+d$, $y=C+d$.
Before the first lift multiply by
$z^B(1+t^2z)^{h-\ell}(1+t^2z+t^3z+t^4z^2)^\ell$.
Before the second lift multiply by $z^C(1+t^2z)^j$, and before the third by $z^d$.
Each lift appends a single fresh maximum. These operations are possible if
$$0\le\ell\le h,\quad B\ge3h+\ell+2,\quad C\ge3j+2,\quad d\ge2.$$
Direct coefficient extraction gives the final fertility
$$
M(v)-Q R(y)-(D+BQ)s+Q[(y+3)h+\ell],\qquad s=U(d)-h-j.
$$
To check this identity, before the first lift the multiplier coefficients are $1,B,T(B)+h,\binom{B+2}3+(B+1)h+\ell$. After each lift the new coefficient of degree $i$ is the sum of the preceding series' coefficients of degrees $1$ through $i+1$.

## Rounding the parameters

Choose the least nonnegative $v_0$ for which $M(v_0)\ge f$ in the residue class
$$
v_0+2\equiv ((f-F)/q)\epsilon^{-1}\pmod q.
$$
Set $v=v_0+q$. Since $M(K^2 q)<f$ for sufficiently large $q$ by the displayed coefficient bounds and $f\ge K^6q^6$, we have $v>10^{10}q$. Also $M(v-2q)<f$ and $R(x)\ge x^3/6$ show $v=O(f^{1/6})$. The increment $[M(x+1)-M(x)]/Q$ equals $E/Q+(x+3)D/Q+T(x+1)+2(x+1)+2$, between $0.49v^2$ and $0.51v^2$ for $v-2q\le x<v$. Hence
$$
0.49qv^2\le (M(v)-f)/Q\le1.02qv^2.
$$

Set $w=\sqrt{qv}$, $y=\lceil12w\rceil$, $B=v-y$, and $A=B+D/Q$. Then $0.99v<A<1.01v$ and $R(y)<0.01qv^2$ for sufficiently large $q$, using $w/v<10^{-5}$. Put $L=(M(v)-f)/Q-R(y)$.

Choose $s$ in the residue class
$$
s\equiv ((M(v)-f)/q^2)\delta^{-1}\pmod q
$$
as close as possible to $(L+(y+3)v/10)/A$. The class is defined by the first congruence and makes $A s-L$ integral. Since $|s-(L+(y+3)v/10)/A|\le q/2$, we have $0.4w^2<s<1.2w^2$ for sufficiently large $q$. Divide $A s-L=(y+3)h+\ell$ by Euclidean division. Then
$$|h-v/10|\le Aq/(2(y+3))+1<w/20.$$
So $0\le\ell<y+3<h$ and $B\ge3h+\ell+2$.

Take $d$ least positive with $U(d)\ge s+h$, and $j=U(d)-s-h$. For sufficiently large $q$ we have $2\le d\le 2w$ and $0\le j\le d$ by the difference $U(d)-U(d-1)=d+1$. Thus $C=y-d\ge3j+2$. These choices meet all constraints and give exactly $f$ by the displayed fertility identity. The length is $O(q+v)=O(f^{1/6})$. Complete all deficient letters as in the uniform-word manuscript. For the finitely many exceptions the original tower construction suffices.

The large $K$ is only for asymptotic existence. Examples can use much smaller scale separations when the explicit checks pass.

Run `python3 sixth.py` with `fourth.py` and `cube.py` beside it and `short_hare.py` in the parent folder. Run `python3 sixth.py 1007976 --count` for a seed of length 55. Completing it with $k=3$ gives 579 letters. The script tries candidate primes in decreasing order and uses the earlier constructions as a fallback. For large $f$ both the candidate prime and the width $v$ are $O(f^{1/6})$ since the search succeeds before dropping below the guaranteed interval. Its independent preimage counter is for small words. The arithmetic tests at $K=10^5$ evaluate cut coefficients without materializing those very large words.
