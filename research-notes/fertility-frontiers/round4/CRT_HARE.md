# Subpolynomial hare witnesses at every fixed multiplicity

**Proposed theorem.** For every fixed $k\ge2$ and every $\varepsilon>0$, the minimum length of a $k$-uniform word of hare fertility $f$ is $O_{k,\varepsilon}(f^\varepsilon)$. This strengthens the variable-multiplicity result and requires neither high-order corrections nor the coefficient box. It still leaves the logarithmic-length problem open. This is a draft proof for independent review.

## Encoding by coprime moduli

Let $f$ be a positive integer. Fix $m\ge2$ and write $N=f^{1/(m+1)}$. We use the transformations in [the short hare note](../SHORT_HARE.md). For every odd $q\ge3$ and integer $0\le s\le(q-2)/3$, there is a word with all multiplicities at most two and cut series beginning with
$$
q+D t+O(t^2),\qquad D=q(q+3)/2+s.
$$
Indeed start with series $z^{q-3s}$, apply $s$ doubled-maximum corrections, then lift once. The length is $q+s$. We use $t$ only as the cut variable.

Suppose $q_i$ are $m$ pairwise coprime odd integers in $[aN,3aN]$, with $a=1/(10m)$, and put $Q=\prod_i q_i$. If integers $s_i$ in the permitted intervals satisfy
$$
s_i Q/q_i\equiv f\pmod {q_i},
$$
join the $m$ control series by exact multiplication. Indeed, if all letters of nonempty $P$ exceed those of nonempty $W$ and $y$ is a fresh maximum, the forced boundary gives $G_{PW}=t(1-t)G_PG_W$. Lifting gives $G_{PWy}=G_PG_W$. Use disjoint ordered alphabets at each of the $m-1$ joins. Next wrap by $z^B$ and lift, where
$$
B=f/Q-\sum_i D_i/q_i.
$$
This is integral by the congruences and coprimality. Also $f/Q\ge N/(3a)^m$ whereas $\sum_i D_i/q_i\le m(3aN/2+2)$, so $2\le B=O_m(N)$ for all sufficiently large $f$. The final constant coefficient is exactly $BQ+\sum_i D_i Q/q_i=f$. This seed has length $O_m(N)$ and maximum multiplicity two. Uniform completion gives the desired length bound once $1/(m+1)\le\varepsilon$. For any remaining $f$ use a singleton for one, or realize $z^f$ and lift once for $f\ge2$.

## Making the congruences hold simultaneously

Use fixed shifts $b_i=i m!$ for $1\le i\le m$, and nonzero signed integers $c_i=\prod_{j\ne i}(b_j-b_i)$. Put $M=2\prod_i|c_i|$. Let $x$ run through integers in $[aN,2aN]$ with $x\equiv1\pmod M$, and take $q_i=x+b_i$. Every prime divisor of each difference $b_j-b_i$ divides $m!$, so $q_i$ is odd and coprime to $c_i$. The $q_i$ are pairwise coprime and in the required range for large $N$. Moreover $Q/q_i\equiv c_i\pmod{q_i}$.

For each $i$, select $u_i$ modulo $|c_i|$ with $f+u_i(1+b_i)\equiv0\pmod{|c_i|}$. Then the residue $s_i\in[0,q_i)$ solving the required congruence satisfies
$$
s_i/q_i=\left\{f/(c_i(x+b_i))+u_i/c_i\right\},
$$
by reducing the integer $(f+u_i q_i)/c_i$ modulo $q_i$. Braces denote fractional part. It suffices for each fraction to lie between $1/12$ and $1/4$. The shifts $u_i/c_i$ take only finitely many values. Thus the result follows from joint equidistribution on the unit torus of the vectors
$$
\left(f/(c_i(x+b_i))\right)_{i=1}^m,
$$
as $f\to\infty$ over integers, with $x$ in this progression.

## Equidistribution proof

For a fixed nonzero integer frequency vector $h$, put $x=1+Mn$ and
$$
F(n)=f\sum_i \frac{h_i}{c_i(1+Mn+b_i)}.
$$
Let $r$ be the first index with $\sum_i(h_i/c_i)(-b_i)^r\ne0$. The Vandermonde determinant gives $0\le r\le m-1$. Expanding at infinity in $x$ and differentiating, for each fixed $j\ge1$ the first nonzero term of $F^{(j)}$ is a nonzero constant times $f x^{-1-r-j}$, with relative error $O_{m,h}(1/N)$ uniformly for $x\asymp N$ in the range used here. Thus the derivatives of orders $m+1$ and $m+2$ have constant signs and respective magnitudes comparable to $N^{-1-r}$ and $N^{-2-r}$, since $f=N^{m+1}$.

Take $H=\lfloor N^{(r+1/2)/m}\rfloor$, which tends to infinity and is $o(N)$. For fixed $0<\theta<1$ and integer shifts $v_1,\ldots,v_m\in[\theta H,H]$, put $P=\Delta_{v_1}\cdots\Delta_{v_m}F$, with $\Delta_v F(n)=F(n+v)-F(n)$. Integrating the derivative $F^{(m+1)}$ over the product of shift intervals gives
$$
|P'|\asymp_{m,h,\theta}H^m N^{-1-r}\asymp_{m,h,\theta} N^{-1/2}.
$$
The sign of $F^{(m+2)}$ makes $P'$ monotone. Hence the exponential sum of $e(P(n))$, where $e(y)=\exp(2\pi i y)$, on the common interval of definition is $O_{m,h,\theta}(N^{1/2})$. To see this directly, the increments $d_n=P(n+1)-P(n)$ are monotone, of constant sign and magnitude comparable to $N^{-1/2}$. Sum the identity $e(P(n))=(e(P(n+1))-e(P(n)))/(e(d_n)-1)$ by parts. Both the maximum and total variation of the reciprocal denominator are $O(N^{1/2})$ by the cotangent formula.

For completeness, averaging a sequence $w_n$ of modulus one on an interval of length $L$ over $H$ translates, extending by zero, and applying Cauchy–Schwarz gives
$$
\left|L^{-1}\sum_n w_n\right|^2
\le(1+H/L)\left(H^{-1}+\frac2H\sum_{v=1}^{H-1}\left|L^{-1}\sum_n w_{n+v}\overline{w_n}\right|\right).
$$
Apply this successively to the phases after zero through $m-1$ differences. Lengths remain comparable to $N$, since at most $mH=o(N)$ endpoints are lost. At each step the shifts below $\theta H$ contribute at most $2\theta+o(1)$, while the other correlations are bounded by the supremum for one further admissible shift. That supremum after $m$ shifts tends to zero by the preceding estimate. Taking successive square roots and then letting $\theta\downarrow0$ proves $L^{-1}\sum e(F(n))\to0$.

This holds for every fixed nonzero integer frequency. The Weyl criterion gives the asserted equidistribution, or one may approximate a nonnegative continuous function supported in each required open box and of positive integral uniformly by trigonometric polynomials. There are finitely many possible translated boxes, each with positive volume. Thus for every sufficiently large $f$ at least one progression value realizes all the digits. This completes the proof.

## Reproduction

Run `python3 crt_hare.py` with `general_hare.py` beside it. The script constructs and counts 20 small actual seeds with two to six coprime moduli by an independent binary recurrence. It then searches the prescribed arithmetic progression with the narrower interval $(1/12,1/4)$ for five fixed large targets of 34, 65, 149, 346 and 742 digits, verifying the signed-shift calculation against direct CRT inversion and the exact output formula. Those checks use integers without expanding the very large words. The theorem is asymptotic for each fixed $m$, and the progression modulus grows rapidly with $m$.
