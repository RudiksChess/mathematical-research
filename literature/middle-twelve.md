# Three independent lengths at hare endpoint twelve

Research draft for Rudik Rompich, developed with OpenAI Codex. This is a candidate proof pending independent review. Notation follows [the normalized prefix bound](middle-prefixes.md) and [the endpoint classification](middle-classification.md).

**Proposition.** At $h=12$, $c(h)=1$ and $\kappa(h)=3$. For all sufficiently large $N$, the maximum number of different reversed middle prefixes through index $i$ in a family of 3-uniform words on $N$ letters with $T=1,H=12$, identical complete endpoint records, and $M=0$, is
$$
 \Theta((i+1)^3),\qquad 0\le i<3N .
$$
The constants are absolute. In particular, there are families with $\Theta(N^3)$ entire middle records despite having only one active gap.

The pair $(3,0)$ is admissible. A longer list would need factors three and four. If a gap $B$ gave four, then $|B|\le3$ by the short-gap bound. At this length $M(B)>0$ implies $H(B)>0$, since the two rules agree until a third equal letter meets a full stack and a constant word has the same output. For $|B|\ge2$, the slot bound gives $H(Bxx)\ge3+2(|B|-1)\ge5$, and a singleton gives three. This excludes four. The formulas for $c,\kappa$ now give the claimed values, and the prefix bound supplies the upper estimate.

## The full crossing identity

Write $u=1+z$, $G(z)=1+z+z^2$, $C=C_2$. For $Y$ ending in the unique maximum $x$ of $Y$, let $B$ be nonempty below $x$. Set $\beta=M(B)$, $\gamma=[z]C(B)$. Then
$$
 C(YBxx)=z^{-1}u^2 G(z) C(Y)C(B)
       -\bigl((2+z)\beta+\gamma\bigr)C(Y)-z^{-1}\beta M(Y).           \tag{1}
$$
Indeed the two fresh terms for $Bxx$ have sum
$$
 C(Bxx)=z^{-2}u^2G(z)C(B)-\beta-z^{-2}\beta-z^{-1}(3\beta+\gamma).
$$
Multiply by $zC(Y)$ for the split and add $\beta z^{-1}(uC(Y)-M(Y))$ for the crossing. This proves (1), including the case of a singleton $Y$.

For $n=|B|$, $v(B)\ge2$, put $X'=YBxx$, $w=1+t$, $\Phi=G(t)/w^2$. Reversing (1) and using $k_{X'}=k_Y+k_B+4$ gives
$$
 R_{X'}=\Phi R_Y R_B
      -t^{n+1}\frac{\beta+(2\beta+\gamma)t}{w^{k_B+4}} R_Y
      -\beta M(Y)\frac{t^{n+|Y|+2}}{w^{k_{X'}}}.                     \tag{2}
$$
This is the step that creates two recoverable lengths even when no new pair is added to the list.

## Constructing the three lengths

Use odd positive integers $a,b,d$. Write $U_s$ for the tight permutation of odd length $s$ from the classification, $Z_2=Q(U_1)$. Form $Y_0=J_1(Z_2,U_a)$ ending in $x$, and $B=Y_0 e x x$ with $e$ a fresh singleton below $x$. Thus $n=a+7$. Use fresh labels in each join and choose disjoint alphabets with the required orders. We have $T(B)=1$ and
$$
 C_3(B)=z^2 u^{n-6}(2+z)(3+3z+z^2),\qquad
 C(B)=u^{n-6}(2+z)(1+z+3z^2+3z^3+z^4).
$$
Indeed $C_2(Y_0)=C_3(Y_0)=zu^{n-6}(2+z)$. Apply the forced hare split and (1) for the singleton gap. In particular $\lambda(B)=6$, $\beta=2$, $\gamma=2n-9$, and
$$
 R_B=\frac{(1+2t)(1+3t+3t^2+t^3+t^4)}{w^3}
$$
is independent of $n$.

Take $Y=U_b$ ending in a new largest letter $y$, with the remaining letters below $y$, and let $X'=Y B y y$. Now $v(X')=1$, $\lambda(X')=6$, $T(X')=1$, and $M(X')=2b$. Indeed the crossing polynomial of $Y$ is $(u^b-1)/z$, with constant $b$. Set
$$
 P=Q(J_1(X',U_d)),\qquad P_0=J_1(P,Z_2).
$$
The first single join multiplies by $u^{d+1}$. The operation $Q$ then multiplies the middle polynomial by $u^2$ and subtracts $2b$. It leaves the hare order at one and raises the middle order to one. Consequently $P_0$ has orders $(0,2,2)$ in channels $(T,M,H)$, with $T(P_0)=1$ and $\lambda(P_0)=12$. By (2),
$$
 R_P=\Phi R_B
 -\frac{t^{n+1}(2+(2n-5)t)}{w^{n+1}}
 -\frac{2t^{n+b+2}}{w^{n+b}}
 -\frac{2b t^{n+b+d+4}}{w^{n+b+d+3}}.                               \tag{3}
$$

Complete $P_0$ by the padding and final triple join of §3 of the classification. The numbers of double labels and private triples are independent of the parameters. The singleton count is $a+b+d+O(1)$, so the completion works uniformly when $a,b,d\le N/8$ and $N$ is sufficiently large. All endpoint records agree. Indeed the tortoise polynomials are powers of $u$, and before completion each hare polynomial is a fixed factor times a power of $u$. In the full separated step the hare polynomial is $zC_3(Y)C_3(Byy)$, where $v(B)=2$ makes every fresh term for $Byy$ free of truncation. All subsequent steps have the same property in the hare channel. At a common length monicity and degree fix the remaining power. The resulting counts are $T=1,H=12,M=0$.

In the middle channel, the final single join forming $P_0$ multiplies the normalized series by $(1+2t)/w$. Padding preserves the normalized series since its middle order stays positive. The final triple join has normalized multiplier $G(t)/w^3$, by the positive-order formula $z^{-1}u^3G(z)$ times the two input polynomials. Thus one can recover $R_P$ through degree $i$ from the observed reversed prefix and $N$ by dividing by known units.

Subtract (3) from $\Phi R_B$. The three successive first nonzero degrees, removing each known term as it is identified, are
$$
 n+1,\qquad n+b+2,\qquad n+b+d+4 .
$$
They recover $a,b,d$ whenever $a+b+d+11\le i$. For $i$ sufficiently large choose positive odd $a,b,d\le\min(N/8,(i-11)/3)$. There are $\gg(i+1)^3$ choices since $i<3N$. For the bounded remaining indices a single word suffices. This proves the proposition. $\square$
