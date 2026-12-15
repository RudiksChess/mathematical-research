# A polynomial threshold for sparse mixed spectra

**Rudik Rompich · Round eighteen · proposed proof for review**

In the [sparse mixed model](../round17/mixed-sparse.md#1-sparse-rows-need-only-a-translation-test), put $N=6n$, where $n$ is the fixed positive first count. Let $M$ be the largest permitted lower multiplicity and $g$ the gcd of that menu. Write $d+1$ for the multiplicity at the top. The [bounded-gap theorem](../round17/mixed-sparse.md#3-a-bounded-gap-suffices-when-both-multiplicities-grow) leaves its threshold in $M$ implicit. I obtain
$$
 M\ge 1000 N^3\lceil\log_2(2N)\rceil,\qquad d\ge M+N+1
 \quad\Longrightarrow\quad J_{n,M,g,d}=J_n^*.
$$
Thus the leading coefficient in the count through $Y$ equals
$2J_n^*/(g M!(M+1)!)$ in units of $(d!Y/n)^{M/d}$ in this range. The count asymptotic still takes $Y\to\infty$ at each fixed menu. This is a quantitative refinement of the classification, separate from the uniform-density question.

## 1. An elementary separation estimate

The argument uses the prime-power resultant idea of Dobrowolski, discussed in [Smyth's survey](https://arxiv.org/abs/math/0701397). Here is a proof with deliberately loose constants. Suppose a finite collection of nonzero algebraic integers is closed under conjugation, with at most $N$ distinct elements, and its maximum modulus is $A>1$. Then
$$
 \log_2 A\ge 1/(18N^2).
$$
Take an element $\alpha$ of modulus $A$ with monic minimal polynomial $F$ of degree $m\le N$. Choose a prime $4m<p<8m$ by Bertrand's postulate. The $p$th powers of the roots of $F$ are distinct. Indeed let $K=\mathbb Q(\alpha^p)$ and $e=[\mathbb Q(\alpha):K]\le m<p$. For $b$ the relative norm of $\alpha$, $b^p=(\alpha^p)^e$. Choose integers $r,s$ with $er+ps=1$. Then $b^r(\alpha^p)^s\in K$ is a $p$th root of $\alpha^p$. Its quotient with $\alpha$ must be one, since a nontrivial $p$th root of unity has degree $p-1>m$. Thus $K=\mathbb Q(\alpha)$.

Consequently the monic polynomial $G$ of the powered roots is irreducible and differs from $F$ by its maximum root modulus. Its integer coefficients are congruent to those of $F$ modulo $p$ by Frobenius applied to symmetric functions. Hence
$|\operatorname{Res}(F,G)|=|\operatorname{Norm}G(\alpha)|\ge p^m$.
In the Vandermonde determinant of the combined $2m$ roots the other two factors have modulus at least one by the nonzero integral discriminants. Hadamard's inequality on the rows of powers $0,\ldots,2m-1$ gives
$$
 p^m\le (2m)^m A^{m(1+p)(2m-1)} .
$$
The desired estimate follows since $(1+p)(2m-1)\le18N^2$.

## 2. A forced nonzero Euler exponent

Use $w=t/(1-t)$ and the [catalogue and integrality test](../round17/mixed-sparse.md#2-a-finite-stabilization-threshold). All stopping words are available since their lengths are at most $3n$. Any cyclotomic factor of index $j$ in the transformed polynomials has $\varphi(j)\le 3n$. The inequality $j\le2\varphi(j)^2$ follows by multiplying the prime power inequalities, with only the factor two costing a loss. Thus all possible indices are below $M$, and entries agreeing after cyclotomic stripping pass the exact translation test, including the sum congruence.

Suppose distinct stripped entries pass the truncated translation test. For their quotient $R(w)$ let $\lambda_i$ be the distinct reciprocals of zeros and poles, with signed multiplicities $m_i$, $1\le i\le h$. By clearing both original denominators to the same degree and cancelling, $\sum |m_i|\le N$. We need integrality of the reduced quotient as a formal series. To avoid assuming this from finitely many coefficients, write $R=C/D$ with coprime monic integer polynomials of degree at most $3n$, of the same nonzero constant $c$. Passing the test implies integral coefficients through order $d$ since the finite translations are integral. If a prime $p$ divides $c$, multiplication by a Bézout identity implies $a/D$ is integral through order $d$ for $a=|\operatorname{Res}(C,D)|$. In fact the Sylvester adjugate gives $a=UC+VD$ with integer polynomials $U,V$. If $D$ is constant we already have $c=1$.

Let $r\le3n$ be the first index with $p\nmid [w^r]D$. In $D(a/D)=a$ the constant forces $p\mid a$. Reduction modulo $p$ forces every coefficient of $a/D$ through index $d-r$ to be divisible by $p$. Divide by $p$ and repeat, giving $\nu_p(a)\ge 1+\lfloor d/r\rfloor$. To contradict this we bound the resultant directly.

At a stop the [nonempty-cut formula](../round15/profile.md#1-extracting-the-two-parameters) for length $m$ is $Q(t)=\sum_j c_j t^{j-1}(1-t)^{m-j}$ with $c_j$ the sum of products of counts on nonempty positive factorizations into $j$ pieces. At degree $m-1$ its transform has coefficients $c_j$. We use this length-based transform to bound the coefficients before cancellation. Each single-piece count on length $b$ is at most $4^b$, since each ordered binary tree shape has at most one input with the specified postorder output, recovered by inorder reading. The number of shapes is at most $4^b$ by Catalan enumeration. Summing over the cuts gives $\sum c_j\le 8^m$. For a product the lengths sum to at most $3n$ since the individual stop counts multiply to $n$ and are at least two. Clear both sides to common degree $3n$ by extra factors $1+w$. Both resulting monic integer polynomials have coefficient absolute sum at most $2^{12n}$. Their monic divisors $C,D$ have coefficient absolute sum at most $2^{15n}$ by the following elementary bound. For a monic polynomial the product of $\max(1,|\rho|)$ over its roots is at most its coefficient norm in absolute sum, by averaging $\log|P|$ on circles of radii decreasing to one. For a single root the mean is $\log\max(r,|\rho|)$ on a circle of radius $r\ne|\rho|$ by the power series for $\log(1-z)$. This product cannot increase on taking a monic factor. Expanding the linear factors now costs at most $2^{3n}$. Hadamard on the Sylvester matrix gives $\log_2 a\le90n^2$. Our lower bound on $d$ contradicts this for any $p\mid c$.

Thus $|c|=1$, and the reciprocal roots are algebraic units. The noncyclotomic hypothesis yields $A=\max|\lambda_i|>1$ by the [elementary Kronecker argument](../round17/mixed-sparse.md#3-a-bounded-gap-suffices-when-both-multiplicities-grow). Set $L_j=\sum_i m_i\lambda_i^j$. Write $R=\prod_{j\ge1}(1-w^j)^{e_j}$ formally. The translation generators $(1-w^{i+1})/(1-w^i)$ force $e_j=0$ for $M+2\le j\le d$ by uniqueness through degree $d$. Then $L_j=\sum_{l\mid j}l e_l$ and Möbius inversion give
$$
 |L_j|\le Nj A^{j/2}
$$
in that interval, by bounding all proper-divisor terms from the original power sums.

Put $b=M+2$. Apply the inverse Vandermonde matrix in the $\lambda_i$ to $L_b,\ldots,L_{b+h-1}$. Its determinant before inversion has modulus at least one by the discriminant of the monic squarefree part. Each cofactor has magnitude at most $N^{N/2}A^{N^2}$ by Hadamard. Reading the component of modulus at least $A^b$ gives
$$
 A^b\le N^{N/2+2}(b+N) A^{N^2+(b+N)/2}.
$$
This is impossible. Indeed the left exponent after cancelling is at least $b/3$, giving at least $b/(54 N^2)$ in base-two logarithms. At $b_0=1000N^3\lceil\log_2(2N)\rceil$ this exceeds $(N/2+2)\log_2 N+\log_2(b_0+N)$ since $N\ge6$ and $b_0+N\le (2N)^8$. The gap increases thereafter by differentiation. This proves the threshold.
