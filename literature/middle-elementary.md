# A two-coefficient proof of the exclusions at six and nine

Appendix to [the small endpoint analysis](middle-small.md). This gives a direct induction in place of the finite closure. Use its equality recursion, including the transitions for $R$ and the case $p=2$ with factor $2+z$. Developed with OpenAI Codex for Rudik Rompich.

Write $\lambda=\lambda_H=2^f3^{j-f}$, where $0\le f\le1$ and $f\le j\le2$. As before
$$
 t=v_T,\qquad d=v_H-v_M,\qquad v=v_M=t+j-d,\qquad R=z^{-v}C_2.
$$
Put $a=R(0)$, $b=[z]R$, $q=2a+b$, $u=1+z$ and $S=\{3,5\}\cup\{7,8,\ldots\}$. All coefficients are nonnegative and $a\ge1$. We claim the following bounds.

| $\lambda$ | $d$ | Requirement |
|---|---:|---|
| $1$ | $0$ | $R=u^n$, $n\ge0$ |
| $2$ | $0$ | $R=(2+z)u^n$, $n\ge0$ |
| $3$ | $0$ | $a\in S$ |
| $3$ | $1$ | Either $a=1$, $b\ge3$, and $t=0$ implies $b\ne4$, or $a\ge3$ and $q\ge7$ |
| $3$ | $2$ | $a=1$, $b\ge3$ |
| $6$ | $1$ | $a=2$, or $a\ge6$ even, or $a\ge11$ |
| $6$ | $2$ | $a=2$, $b\ge7$ |
| $9$ | $1$ | $a\in S$ |
| $9$ | $2$ | Either $a=1$, $b\ge6$, or $a\ge3$ and $q\ge7$ |
| $9$ | $3,4$ | $q\ge5$ |

No restriction is needed at $d=0$ for $6,9$. Always $0\le d\le2(j-f)$, since only the separated three-maximum operation can increase $d$ beyond sums of child deficits, and that operation supplies a factor three. A drop at $v=0$ occurs only on a child with $t+j\ge1$, hence $d=t+j\ge1$.

## Induction

Multiplying by $u^n$ keeps $a$ and adds $na$ to $b$. An ordinary lift at $v\ge1$ does this with $n=2$. A drop at $v=0$ reduces $d$ by one and replaces $a$ by $q$. A repeated-maximum transition with one final maximum and positive hare order in its right child is a lift or drop on that child followed by multiplication with the left child. This description of the coefficient operation does not require assigning a new tortoise order to the right child. The two exceptional right factors $2+z$ and $3+3z+z^2$ have the same data as factors with $(\lambda,d)=(2,0)$ and $(3,0)$ respectively.

The rows for $1,2$ follow immediately. For $3$, the seed $2122$ has $d=1$, $R=u^3$. The separated three-maximum transition applied to $R=u^n$ has input $v=t\ge1$. At $v=1$ the output has $d=1$, $a=n+3$ and $b\ge\binom{n+3}2$. At $v\ge2$ it has $d=2$, $a=1$, $b=n+3$. A drop from $d=2$ gives $a\ge5$ at $d=1$. A drop from $d=1$ requires $t=0$ and gives $a=5$ or $a\ge7$ at $d=0$.

To check the special clause at $(\lambda,d,a)=(3,1,1)$, observe that $b$ starts at three and never decreases along steps retaining this triple. Every ordinary lift increases it by at least two. A forced concatenation increases $t$ by at least one. For a repeated-maximum product without a drop and with $t=0$, both child orders $t$ must be zero. Its right child would have to have both $t+j\ge1$ and $v\ge1$, impossible for either $(\lambda,d)=(1,0)$ or $(3,1)$ when $t=0$. Thus a state with the triple and $t=0$ either is the seed or has had a lift contributing at least two to $b$. In particular $b\ne4$.

For $6,9$, first consider products of two prime-factor rows. Any drop in the right factor has already been covered above. At $6$, deficit one gives twice the leading coefficient of the $(3,1)$ row. Deficit two gives $a=2$, $b\ge2\cdot3+1=7$. At $9$, deficit one uses the rows $(3,0)$ and $(3,1)$, so $a\in S$. Deficit two uses either $(3,0)$ and $(3,2)$ or two copies of $(3,1)$. In the latter case, if both constants are one then $b\ge6$. Otherwise $a\ge3$ with $q\ge7$, as in the first case. At deficits three and four at least one child uses $(3,2)$, so $b\ge3$.

For the separated three-maximum operation the new deficit is $d+\min(v,2)$ and the new first two coefficients satisfy
$$
 \begin{array}{c|c}
 v & \text{new coefficients}\\ \hline
 0 & a'\ge3a+3b\\
 1 & a'=3a+b\\
 \ge2 & a'=a,\quad b'=3a+b .
 \end{array}
$$
This follows directly from the drop formula for $u^3R$ and the nonnegative second term. The input has $t\ge1$. For $6$ the input has $\lambda=2,d=0,v\ge2$, giving $a'=2,b'\ge7$. For $9$ the input has $\lambda=3$ and the new deficit is at least two. At $v=0$ the input has $d=2$ and $b\ge3$, giving $a'\ge12$. At $v=1$ the input has $d\ge1$ and $a'\ge6$. At $v\ge2$ the new deficit is two only if the old one is zero, giving $a'\ge3,b'\ge9$. Otherwise $b'\ge3$ suffices.

Finally, a drop from deficit two gives $a'\ge11$ for $6$ and $a'\ge7$ for $9$. A drop at a higher deficit gives $a'\ge5$. All remaining operations multiply by powers of $u$, preserving the required bounds. This proves the table.

## Exclusions

For the prefix of the final three maxima, $t=1$ and $j=2$, so $v=3-d$. The predicted middle count is
$$
 M=
 \begin{cases}
 0 & d=0,\\
 a & d=1,\\
 3a+b & d=2,\\
 3a+3b+[z^2]R & d=3 .
 \end{cases}
$$
At $d=2$ the lower bounds are $13$ for $6$ and $9$ for $9$. At $d=3$ only $9$ is possible and $2a+b\ge5$ forces $a+b\ge3$, giving $M\ge9$. Thus the positive possibilities at $6$ lie in $\{2,6,8\}\cup[10,\infty)$ and at $9$ in $\{3,5\}\cup[7,\infty)$, with integer intervals understood. The constructions in the companion note attain all of them.
