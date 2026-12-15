# Typical log fertility under sparse repetitions

Working proof, December 15, 2026. All logarithms in this note are base two.
The maps are the first-maximum (hare) and last-maximum (tortoise)
recursions of [Defant and Kravitz](https://arxiv.org/abs/1809.09158).
The argument below is separate from the moment comparison. It never
differentiates a limit of moments.

## Claim

Choose an input $X$ uniformly among arrangements of any prescribed multiset
of size $N$, with largest multiplicity $K$. Write $F_S(y)$ for the number
of such inputs that give output $y$ in one pass of $S$. For either map, if
$K(1+\log N)^2=o(N)$ then
$$
 \frac{1}{N}\log F_S(S(X))\longrightarrow h
 \qquad\text{in }L^1\text{ and in probability},
$$
with the **same positive constant** as on permutations. In particular
the conditional Shannon entropy $H(X\mid S(X))$ divided by $N$ tends to $h$.
The convergence concerns the output of a uniform input. Sampling a uniform
target instead would include unattainable words.

## Step 1. The ordinary permutation limit

For a uniform permutation $P$ of length $n$ let $Y=s(P)$ be its ordinary
stack-sort output. Put $A_n=\log F_s(Y)$ and $a_n=\mathbb E A_n$.
Set $A_0=a_0=0$. Let $I$ be the number of entries preceding the maximum.
Write $P=L\,n\,R$. Given $Y$ and $I=i$, the two output segments are fixed.
The number of input permutations with this split is
$F_s(s(L))F_s(s(R))$, using the actual label sets or their increasing ranks.
Different splits represent disjoint inputs. Thus pointwise
$$
 A_n=A(L)+A(R)+Z(P),\qquad
 Z(P)=-\log \Pr(I=i\mid Y)\big|_{i=I}.
$$
The last notation evaluates the conditional mass at the realized split.
Let $z_n=\mathbb E Z(P)=H(I\mid Y)$. Then $0\le z_n\le\log n$ and
$z_2=1$. Given $I$, the two standardized pieces are uniform. Hence
$$
 a_n=z_n+\frac2n\sum_{i=0}^{n-1}a_i,\qquad
 \frac{a_n}{n+1}=\frac{z_n}{n+1}+
       \sum_{j=1}^{n-1}\frac{2z_j}{(j+1)(j+2)}.
$$
The second identity follows by subtracting the recurrence at consecutive
sizes after multiplying by the size. In particular
$$
 h=\sum_{j\ge1}\frac{2z_j}{(j+1)(j+2)}
 \quad\text{exists},\qquad h\ge1/6,\qquad a_n=nh+O(\log(n+1)).
$$

To see concentration, represent the input as the relative ranks of independent
continuous random variables. Expand the pointwise recurrence as a sum of
nonnegative tolls $Z$ over the maximum Cartesian tree. Keep only nodes with
subtree size at most a fixed $b$. The subtree interval of position $i$ lies
strictly between its nearest greater entries on both sides, taking positions
$0,n+1$ as sentinels. This follows directly by cutting recursively at maxima.
A window of radius $b+1$ therefore determines the retained toll at $i$, including
whether it is retained. It depends only on relative ranks and is bounded by
$2b$ since a given postorder has at most $4^b$ plane binary tree shapes.
Terms at distance greater than $2b+2$ are independent. The truncated sum
has variance $O_b(n)$ and its normalized expectation converges to the partial
series through $b$ by the same recurrence with $z_j=0$ for $j>b$.
The expected omitted sum divided by $n$ tends to the nonnegative series tail.
First let $n$ and then $b$ tend to infinity to obtain $L^1$ convergence.

## Step 2. Couple tied words and permutations

Draw $X$ as in the claim and assign each letter class its consecutive ranks,
in independent uniform orders on its occurrences. The resulting input $P$
is uniform on permutations. Put $Z=s(P)$ and let $V$ be the postorder of the
original word tree with each occurrence replaced by its assigned rank, **without
rebuilding the tree**. Conditional on $S(X)$, $V$ is a uniform refinement:
for each fixed $X$ the postorder simply permutes the occurrences. Consequently
$$
 \Pr(V=v)=F_S(\mathrm{coarsen}(v))/N!,\qquad
 \Pr(Z=z)=F_s(z)/N!.
$$

Mark both positions of every pair of equal letters having no strictly larger
letter between them. Let $B$ count marked positions. Deleting their assigned
ranks from both postorders leaves identical sequences. Indeed in any recursive
interval, all occurrences of its maximum split the interval into smaller
gaps. Both traversals emit the gap traversals in the same left-to-right order.
If the maximum is repeated there, all those copies are marked, so their placement
does not matter. A single maximum is emitted last under both rules. Induct on
the smaller gaps, using the same global marks in each.

For a class of size $r$ with $t$ larger occurrences, any specified pair of
its occurrences has no larger letter in between with probability $2/(t+2)$:
the pair must be adjacent in the relative order on those $t+2$ positions.
Therefore
$$
 \mathbb E B\le \sum_{\rm classes} 2r\min\{1,(r-1)/(t+2)\}
 =O(K(1+\log N)).
$$
For clarity, the class bound follows by taking the smaller of $r$ and
$4\binom r2/(t+2)$, then relaxing. Classes with $t<K$ contain fewer than
$2K$ positions altogether. For the rest sum $r/t\le2\log_e(1+r/t)$
over successive classes in descending order, which telescopes.

Given either postorder and $B=b$, the other can be encoded by specifying
the $b$ deleted positions and reinserting their ranks, in a prescribed rank
order, at positions in the evolving list. There are at most $N^{2b}$ choices.
Hence both conditional entropies are at most
$\log(N+1)+2\mathbb E[B]\log N$.
For any coupled finite variables $V,Z$, the absolute difference of their
self-informations has expectation at most $H(V\mid Z)+H(Z\mid V)$,
by factoring their joint mass in both orders. Using the displayed marginal
probabilities yields the explicit comparison
$$
 \mathbb E\big|\log F_S(S(X))-\log F_s(s(P))\big|
 \le 2\log(N+1)+4\mathbb E[B]\log N.
$$
Divide by $N$ and apply Step 1. The Shannon entropy assertion follows because
inputs conditional on any realized output are uniform on its fiber.

## Scope

This proves a proposed typical-rate statement, not an exact evaluation of
$h$. It does not identify the rate of the arithmetic mean of fertility.
The arguments remain subject to independent review and a priority check.
