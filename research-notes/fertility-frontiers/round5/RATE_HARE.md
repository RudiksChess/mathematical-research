# A quantitative subpolynomial bound at fixed multiplicity

**Proposed theorem.** For each fixed $k\ge2$, every positive integer $f$ is the hare fertility of a $k$-uniform word of length
$$
 \exp\big(O_k((\log(2f))^{3/4})\big).
$$
The proof quantifies [the coprime-modulus construction](../round4/CRT_HARE.md). It uses the explicit mean-value bound in [Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta function*, Theorem 3](https://www.ford126.web.illinois.edu/wwwpapers/zetabd.pdf), also available [on arXiv](https://arxiv.org/abs/1910.08209). The product-shift argument below adapts the method of his Lemma 5.1 to our rational phase. We give its details since that lemma is stated for a different phase. This is a written proof for independent review. The logarithmic-length question remains open.

## 1. The parameters and the required box

Let $m\to\infty$, let $N=f^{1/(m+1)}$, and assume for now that $\log N\ge m^3$. All asymptotics below are uniform in this range. Set
$$
 a=1/(10m),\quad b_i=i\,m!,\quad c_i=\prod_{j\ne i}(b_j-b_i),\qquad
 M=2(m!)^m,\qquad 1\le i\le m .
$$
Since $|c_i|=(m!)^{m-1}(i-1)!(m-i)!$, every $c_i$ divides $M$. Take $x=1+Mn\in[aN,2aN]$, with $n$ integral, and put $q_i=x+b_i$, $Q=\prod_i q_i$. There are $L=N^{1-o(1)}$ consecutive choices of $n$, since $\log M=O(m^2\log m)$. Every prime factor of a difference $b_j-b_i$ divides $m!$ and hence divides neither $q_i$ nor $q_j$. Thus the $q_i$ are odd, pairwise coprime, and $Q/q_i\equiv c_i\pmod{q_i}$.

Choose $u_i$ satisfying $f+u_i(1+b_i)\equiv0\pmod{|c_i|}$. The residue $s_i\in[0,q_i)$ solving $s_iQ/q_i\equiv f\pmod{q_i}$ satisfies
$$
 s_i/q_i=\left\{\frac{f}{c_i(x+b_i)}+\frac{u_i}{c_i}\right\}.
$$
By the construction in CRT_HARE.md it suffices to have every fraction in $(1/12,1/4)$. Indeed, the available word for digit $s_i$ has length $q_i+s_i$ and initial cut coefficients $q_i,D_i=q_i(q_i+3)/2+s_i$. Multiply these series by separated joins, wrap by $z^B$ for $z=(1-t)^{-1}$, and lift once, where
$$
 B=f/Q-\sum_i D_i/q_i .
$$
The congruences make $B$ an integer. Since $aN\le q_i\le3aN$ for large $m$, we have $N/(3a)^m\le f/Q\le N/a^m$ and $\sum_iD_i/q_i\le m(3aN/2+2)$. Hence $B\ge2$, and the total seed length is $O(N(10m)^m)$. No multiplicity exceeds two.

Write $e(y)=\exp(2\pi i y)$. We show that for some absolute $c>0$ and every nonzero integral frequency vector $h$ with $\max_i|h_i|\le100^m$,
$$
 \frac1L\left|\sum_n e(F(n))\right|\le N^{-c/m^2},
 \qquad F(n)=f\sum_i\frac{h_i}{c_i(1+Mn+b_i)}. \tag{1}
$$

## 2. Controlling the derivatives uniformly

Let $r$ be the first index with $A_r=\sum_i(h_i/c_i)(-b_i)^r\ne0$. The Vandermonde determinant gives $0\le r<m$. Write $d=m-r$ so $1\le d\le m$. Since every $c_i$ divides $M$, one has $|A_r|\ge1/M$. For $1\le j\le 2d+2$ and $aN\le x=1+Mn\le3aN$ we have
$$
 \frac{F^{(j)}(n)}{j!}
 =(-1)^j f M^j x^{-1-j-r}\binom{j+r}{r}A_r(1+o(1)).
$$
In fact the expansion in $1/x$ has coefficient $\binom{j+p}p A_p$ after the common factor $(-1)^j fM^j x^{-1-j}$. For $p>r$, use $|A_p|\le m100^m(m\,m!)^p$ and $\binom{j+p}p\le 2^{j+p}$. After division by $|A_r|x^{-r}$, the tail is at most $\exp(O(m^2\log m))/N=o(1)$ by a geometric sum. The leading factor has logarithm, in absolute value, differing from $(d-j)\log N$ by $O((j+1)m^2\log m)=o(d\log N)$. In particular each such derivative has constant sign, and for all sufficiently large $m$,
$$
 N^{d-j-0.01d}\le |F^{(j)}(n)/j!|\le N^{d-j+0.01d}. \tag{2}
$$
When $d\le64$ we can and do replace $0.01d$ by $0.01$ since the error divided by $\log N$ then tends to zero.

## 3. The bounded values of d

For $1\le d\le64$, repeat the elementary difference argument from CRT_HARE.md with $d$ shifts, each between $N^{0.4/d}$ and $H=\lfloor N^{0.5/d}\rfloor$. After $d$ differences, the first derivative is the integral of $F^{(d+1)}$ over the product of those shift intervals starting at zero. It is monotone by the sign of $F^{(d+2)}$ and its absolute value is between $N^{-0.62}$ and $N^{-0.48}$ by (2), including constant factorial factors. Summation by parts with the monotone phase increments gives a sum $O(N^{0.62})$, hence normalized size at most $N^{-0.3}$ for large $N$.

For clarity, if $E_j$ is the supremum of normalized magnitudes after $j$ admissible shifts on their common intervals, van der Corput's averaging inequality gives
$$
 E_j^2\ll H^{-1}+N^{0.4/d}/H+E_{j+1}.
$$
The intervals all have length $L-O(dH)=N^{1-o(1)}$, and the middle term bounds the omitted short shifts trivially. Iterating yields $E_0\ll N^{-0.1/(d2^d)}$. There are only 64 values of $d$, so this proves (1) for them with an absolute positive constant.

## 4. A bilinear polynomial estimate

For $d\ge65$ put $K=2d$, $P=\lfloor N^{0.24}\rfloor$. Let $J_{s,K}(P)$ count pairs of $s$-tuples in $[1,P]$ having equal power sums of each order $1,\ldots,K$. By the second part of Ford's Theorem 3, for $K\ge129$ there is an integer $1\le s\le4K^2$ with
$$
 J_{s,K}(P)\le K^{3K^3}P^{2s-K(K+1)/2+0.001K^2}. \tag{3}
$$
The constants here weaken those of the theorem. We use the same $s$ for both variables.

For real $\alpha_1,\ldots,\alpha_K$ let
$$
 U=\sum_{1\le y,z\le P}e\left(\sum_{j=1}^K\alpha_j(yz)^j\right),
 \quad X_j=sP^j,
 \quad W_j=\sum_{|b|\le X_j}\min\{X_j,(2\|\alpha_j b\|)^{-1}\}.
$$
Here $\|\cdot\|$ is distance to the nearest integer and the minimum equals $X_j$ when the distance is zero. We claim
$$
 (|U|/P^2)^{2s^2}\le P^{-4s} J_{s,K}(P)^2\prod_{j=1}^K W_j . \tag{4}
$$
Indeed, applying Hölder in $z$ and absorbing phases into weights $|\epsilon_z|=1$ gives
$$
 |U|^s\le P^{s-1}\sum_{\mathbf c} n(\mathbf c)|V(\mathbf c)|,
 \qquad V(\mathbf c)=\sum_{z\le P}\epsilon_z e\left(\sum_j\alpha_j z^j c_j\right),
$$
where $n(\mathbf c)$ counts $s$-tuples of $y$ with power sums $c_j$. Hölder again bounds the $2s$-th power of the last sum by
$$
 \left(\sum n\right)^{2s-2}\left(\sum n^2\right)
 \sum_{1\le c_j\le X_j}|V(\mathbf c)|^{2s}.
$$
The first two sums are $P^s$ and $J_{s,K}(P)$. Expand the last sum, grouping pairs of $z$-tuples by the vector $\mathbf b$ of differences of power sums. The multiplicity at each difference is at most $J_{s,K}(P)$ by Cauchy–Schwarz applied to $\sum_{\mathbf c}n(\mathbf c)n(\mathbf c+\mathbf b)$. The geometric sums over $c_j$ are bounded by the summands in $W_j$. Combining the factors proves (4).

For $0<|\alpha|\le1/2$, the elementary bound needed here is
$$
 X^{-2}\sum_{|b|\le X}\min\{X,(2\|\alpha b\|)^{-1}\}
 \ll \log(2X)(|\alpha|+X^{-1}+(|\alpha|X^2)^{-1}). \tag{5}
$$
Group $b$ by the nearest integer to $\alpha b$. There are $O(1+|\alpha|X)$ groups. Within one group the distances on either side of the integer are spaced by $|\alpha|$, giving $O(X+|\alpha|^{-1}\log(2X))$ per group by the harmonic sum.

## 5. Product shifts

Average the original exponential sum over translates $n\mapsto n+yz$, $1\le y,z\le P$. The normalized endpoint error is at most $2P^2/L$. All shifted points are in the extended range of (2) for large $m$. Expand $F(n+yz)$ around $n$ through order $K$, writing $\alpha_j=F^{(j)}(n)/j!$. The Taylor error is at most
$$
 N^{d-(2d+1)+0.01d}P^{2(2d+1)}\le N^{-0.03d-0.52}.
$$
Thus it suffices to bound $|U|/P^2$ uniformly at each $n$.

For $1.2d\le j\le1.4d$, estimate (2) gives
$$
 |\alpha_j|\le N^{-0.19d},\qquad
 X_j\ge N^{0.23j},\qquad
 |\alpha_j|X_j^2\ge N^{0.99d-0.54j}\ge N^{0.234d}.
$$
Consequently (5) gives $W_j/X_j^2\le N^{-0.17d}$ for large $m$, absorbing the logarithm uniformly. There are at least $0.18d$ such indices for $d\ge65$. For all other indices $W_j/X_j^2\le3$. Inserting these estimates and (3) in (4), and using $\prod_j X_j^2=s^{2K}P^{K(K+1)}$, yields
$$
 (|U|/P^2)^{2s^2}
 \le K^{6K^3}s^{2K}3^K P^{0.002K^2}N^{-0.0306d^2}
 \le N^{-0.02d^2}.
$$
For the last inequality $P^{0.002K^2}\le N^{0.00192d^2}$, and $O(d^3\log(2d))=o(d^2\log N)$ uniformly. As $s\le16d^2$, taking roots gives $|U|/P^2\le N^{-1/(25600d^2)}$. The endpoint and Taylor errors are smaller. This proves (1) for all remaining $d$ after decreasing the absolute constant.

## 6. Recovering the digits

The periodic triangular function
$$
 \psi(t)=\max(0,1-12\|t-1/6\|)
$$
is positive precisely on $(1/12,1/4)$ modulo one. Its integral is $1/12$. The untranslated triangle centered at zero is a normalized convolution of two equal interval indicators of length $1/12$, so its Fourier coefficients are nonnegative and have sum one, with nonzero coefficients bounded by $12/(\pi^2j^2)$ at frequency $j\ne0$. Translations preserve their absolute values. Thus the Fourier series of the product of $m$ translated triangles has coefficient absolute sum one, constant coefficient $12^{-m}$, and tail outside $\max|h_i|\le100^m$ of absolute sum $O(m100^{-m})$. Averaging $\prod_i\psi(s_i/q_i)$ over $n$, we obtain from (1)
$$
 12^{-m}+O(m100^{-m}+N^{-c/m^2}).
$$
This is strictly positive as soon as $m$ is sufficiently large and $\log N\ge C m^3$ for a sufficiently large absolute $C$. Hence the required digits exist.

Finally choose $m=\lfloor c_0(\log f)^{1/4}\rfloor$ for a sufficiently small fixed $c_0>0$. Then $\log N\ge C m^3$ eventually, and
$$
 \log\big(N(10m)^m\big)=(\log f)/(m+1)+m\log(10m)=O((\log f)^{3/4}).
$$
The original multiplicity completion increases length by at most a constant factor depending on $k$. The finite remaining cases follow from the ordinary tower construction.

## 7. Finite checks

Run `python3 rate_hare.py`, using only the Python 3.9+ standard library. With the shorter period $2(m!)^m$, the script searches the required progression for five targets of 34, 53, 83, 129 and 198 decimal digits in dimensions two through six, checking the signed phase formula against direct modular inversion and then recomputing the final count. It also makes 416 exact rational comparisons of derivative expansions with prescribed vanishing moments and checks (4) in 756 finite cases using Gaussian integer phases. These test the algebra, without asserting that the proof's asymptotic thresholds hold at these small dimensions or materializing very large words.
