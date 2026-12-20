# The ceiling of the current two-factor weight

**Research draft for Rudik Rompich · prepared with OpenAI Codex**

The [previous sieve deduction](../frontiers/sieve.md) extends to $0<\alpha\le0.09010$. More importantly, the limiting main term of that particular choice of weight and levels has a unique zero in $(0.09010,0.09012)$ in the range $0.09\le\alpha<1/11$. Increasing numerical precision alone cannot extend this approach to $0.091$.

## Arithmetic conclusion

For $X^{1/2}<Q\le X^{10901/20000}$ and $(C,Q)=1$, the proposed uniform count of squarefree $n\in(X,2X)$ in the class $C$ having at most two prime factors, all exceeding $X^{0.09010}$, is
$$
 \gg \frac{X}{\varphi(Q)\log X}.
$$
Together with the [existing combinatorial deduction](../next/transition.md) this would give simultaneous lower examples at the proposed two-term scale on $\gg_\alpha X^{(1-\alpha)/2}\log\log X/\log X$ indices for fixed $0<\alpha\le0.09010$. Semiprimes are included. The numerical test gives no lower bound for primes alone.

## Input audit and parameters

I checked the following points of the [original argument](../frontiers/sieve.md#sieve-inputs-and-audit).

* [Wu, Lemma 4.1, printed p. 540](https://www.dml.cz/bitstream/handle/10338.dmlcz/152456/CzechMathJ_74-2024-2_13.pdf#page=7) states the bilinear bound with lengths $x^{1-3\epsilon}/Q$ and $x^{1/2-4\epsilon}/Q^{3/4}$. The dyadic subtraction at $x=X,2X$ is valid since both lengths increase with $x$ and the same coefficients may be extended by zeros. The condition $x^{2/5}<Q\le x^{2/3-6\epsilon}$ holds at both endpoints for small fixed $\epsilon$. This uses Wu's bilinear lemma. The least-almost-prime conclusion of Wu's Theorem 1.1 alone gives no dyadic count.
* [Iwaniec, Theorem 1, printed pp. 308–309](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=2) allows separate supports $u\mid P(z),v\mid P(z)$ with remainder $r(uv)$ even if $u,v$ share primes. Use the multiplicative density $1/d$ on all supported integers. The higher-power sum in condition (2) is $\ll1/w$. Condition (1) is one-sided so deleting the primes of $Q$ is harmless. The coefficients in (9) are common across sequences with fixed split parameters. This commonality matters when folding the prime variable into the first coefficient on a dyadic block.
* In that folding argument, for fixed prime block $[P,P')$, the same threshold $Z'\le P$ is used for every $p$ in the block. The sieve integers dividing the product of primes below $Z'$ cannot contain any prime of the block. Thus an index $pu$ determines $p$ uniquely, which even avoids the bounded-multiplicity loss there. In the integral penalty one takes the blocks after restricting the range at each fixed integration variable.

For $\beta=(1+\alpha)/2$ put
$$
 M=X^{1-\beta-3\epsilon},\quad N=X^{1/2-3\beta/4-4\epsilon},
 \quad D=MN,\quad y=M/2,\quad z=D^{1/6}.
$$
The limiting exponent of $D$ is $d=(5-7\alpha)/8$. At $\alpha=0.09010$, $d=43693/80000$ and $d/6>0.09010$ with strict slack. The limiting parameters of the [moving cutoff](../frontiers/sieve.md#a-moving-cutoff-for-the-smallest-prime) are
$$
 r=1/6,\qquad m=\frac{4(1-\alpha)}{5-7\alpha},\qquad
 h=\frac{4(1+\alpha)}{5-7\alpha},\qquad \tau=2m-h .
$$
Throughout the interval under study $h-m<r$ is equivalent to $\alpha<1/11$, $r<h/2<h-r<m<1$, and $h-r>1/2$. These are the strict inequalities needed in the transformed integrals. The prime-square error from the union bound is $O(X/(Qz)+y)$, smaller than the asserted scale because the exponent of $M$ has $3\epsilon$ slack. As in the original proof, one chooses fixed $\epsilon$ and the sieve-function tolerance only after obtaining strict positivity of the limiting main term.

## Locating the unique zero

Use $L,J,A,B$ from [the integral calculation](../frontiers/sieve.md#a-check-without-floating-point-quadrature), and write $g(v)=\log(v-2)/(v-1)$, $c=1/(1+v)$, $w=1-v/6$. The margin is
$$
 R=(2m-h)L-A(m)-\int_3^5 g(v)B(v)\,dv .
$$
To see its sign changes at most once, use $h=6m-4$ and the strict increase of $m$ with $\alpha$. Write
$$
 A(m)=\int_r^m\frac{m-t}{t(1-t)}\,dt,\qquad
 B(v)=\int_r^c\frac{m-t}{t(1-t)}\,dt+
       \int_c^w\frac{m-h+(1-t)/v}{t(1-t)}\,dt .
$$
The derivative of $A(m)$ with respect to $m$ is positive. The derivative of $B(v)$ is bounded below by $-5\int_r^{1/2}dt/(t(1-t))=-5\log5$. Since $L\ge\log5$ and $g$ is increasing on $[3,5]$,
$$
 \frac{dR}{dm} \le -4\log5 + 5\log5\cdot\frac{\log3}{2}<0 .
$$
This also pinpoints the limitation to the fixed choice $z=D^{1/6}$ and $y=M/2$.

Run `python3 -B sieve.py` here. [The rational certificate](sieve.py) adapts the original one-sided calculation to enclose the integrals on both sides with 16,384 intervals. It uses positivity and monotonicity of $g(v)$, $\log(5/v)$ and $B(v)$ in their respective directions. On $1\le x\le5$ the ratio $(x-1)/(x+1)$ is at most $2/3$, so bounding the tail after the 50th odd power term and rounding each term down at scale $10^{16}$ gives absolute log error below $51\cdot10^{-16}$.

| $\alpha$ | Lower bound for $10^6 R$ | Upper bound for $10^6 R$ |
|---:|---:|---:|
| 0.09010 | 20 | 55 |
| 0.09012 | −54 | −20 |

Both signs are strict. To improve the second endpoint, one could try to handle a range of primes above $M$ by a separate upper estimate as in Wu's treatment. Such an extension would need a uniform dyadic error analysis. The above computation only audits and refines the inherited sieve argument. The published bilinear theorem and the underlying word bounds were not independently proved here.
