# Equality criterion for the support comparison

This addendum uses the notation and weak comparison of the forest-cost proof in [the support note](../round3/support.md). Let $H$ denote the profile above an adjacent pair and $L$ that below it. Profiles list multiplicities in descending letter order. Write $S_0$ for the number of targets having positive common count.

For $1\le a<b$, the equality
$$
 S_0(H,a,b,L)=S_0(H,b,a,L)
$$
holds **if and only if** one of the following occurs.

1. $L$ is empty.
2. $H$ has exactly one class, $L=(1)$ and $(a,b)=(1,2)$.

In all other cases the left side is strictly larger.

## A single lower gap

Let $X$ count runs of the higher letter in the pair and $Y$ runs of the lower. The two-letter transform from the support proof has exact antisymmetric part
$$
 R_{Y,X}-R_{X,Y}=
 \frac{R(1+tY)(1+tX)XY P(Y-X)(V-A)}
 {\Delta(X,Y)\Delta(Y,X)},
$$
where
$$
 \Delta(X,Y)=(1-PX)(1-PY)-XY[A+PY(V-A)],
 \qquad V-A=(1-t)v,\quad P=tD.
$$
For a single gap, the coefficient differences favoring more $Y$ runs at $(1,2)$ and $(1,3)$ are therefore respectively
$$
 [XY^2](R_{Y,X}-R_{X,Y})=(1-t)t R D v,
 \qquad
 [XY^3](R_{Y,X}-R_{X,Y})=(1-t)t^2 R D v(1+2D).
$$
For a cost limit $k$, sum the coefficients through degree $k$ in $t$, or equivalently extract $[t^k]$ after dividing by $1-t$.

Assume $L$ is nonempty. Then $D=TR-1$ has positive constant term in $t$ at this content since the sorted lower word has cost one. Also $v$ and $R$ have empty-content constant one. Hence the $(1,2)$ difference is strictly positive at cost limit one. At cost limit two, the $(1,3)$ difference is strictly positive. The $(1,2)$ difference is also strictly positive at limit two when there are at least two lower occurrences, by allocating one occurrence to $R$ with cost one and the remaining sorted lower word to $D$ with cost zero.

## Embedding the gap

The support proof gives weak comparison for every fixed pattern of the higher subsequence and empty versus nonempty gaps and for every paired complementary run total. A single strict contribution suffices. Use one nonempty gap containing all occurrences of the pair and of $L$.

* If $H$ is empty, the full word is this gap, with cost limit one.
* If $H$ has at least two classes, put all higher letters except the maximum in sorted order before the gap and all copies of the maximum after it. The prefix has forest cost one and its last (largest) run forces a tree boundary before the gap. Thus the subword before the final maximum run has cost one plus the gap cost. For support this total must be at most two, giving gap limit one.
* If $H$ has one class, every supported word ends with its entire maximum run, so there is only the initial gap with cost limit two.

For the pair of run totals $(1,r)$ versus $(r,1)$, conversion to multiplicities contributes the positive factor
$$
 \binom{b-1}{r-1}-\binom{a-1}{r-1}
$$
whenever $2\le r\le b$. The strict cases above now follow by taking $r=2$ or $3$.

If $L$ is empty then $D=0$ and the transform is symmetric for every gap, giving equality. In the remaining exceptional case there is only the single gap at cost limit two, and the only unequal feasible run totals are $(1,2)$ versus $(2,1)$. At lower content $(1)$ the series $R D v$ has coefficient one, constant in $t$, so the cumulative difference at limit two vanishes. This finishes the characterization.
