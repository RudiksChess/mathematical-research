# One near-maximal value forces many on the same prime row

This is a proposed equivalence at the sharp scale. It uses the [inverse theorem](inverse.md) and the [upper theorem](../round8/upper.md). It requires no extra assumption on primes in progressions.

Let $p$ tend to infinity through **any sequence of primes**, $t=\log p$, $L=\log t$, $R=t^2/L$. The following three properties are equivalent along that sequence.

1. $\log M(p)=(1/4+o(1))R$.
2. $\log|\mathcal J_p|=(1/4+o(1))R$.
3. The local arithmetic data below exist.

In fact (1) implies that $\mathcal B_p$ contains at least $\exp((1/4-o(1))R)$ distinct values each at least $\exp((1/4-o(1))R)$. Thus either prime-row limsup reaching $1/4$ forces the other to reach it on the same subsequence. This does not prove the existence of that subsequence.

## Local data for property 3

Take a list of nonempty words $V_i$ of multiplicity at most two with
$$
 h_i=H(V_i)\ge2,\quad d_i=D_H(V_i),\quad
 h=\prod_i h_i=p^{1/2+o(1)},\quad
 \max_i |V_i|=p^{o(1)}.
$$
Use $e(V)=\min\{j:C_j^T(V)>0\}$, one less than the minimum number of positive tortoise pieces. Require
$$
 p\equiv\sum_i(h/h_i)d_i\pmod h,\qquad
 \sum_i e(V_i)=o(t/L). \tag{1}
$$
At least $(1/2-o(1))t/L$ entries must have **prime** $h_i$ and the form $Y_i v_i$ with unique maximum $v_i$, nonempty $Y_i$ and $H(Y_i),T(Y_i)>0$. Call these available entries. Such entries are themselves tortoise-positive. The congruence forces pairwise coprimality of the $h_i$, since a prime dividing two of them would divide $p$ while $h<p$.

## Necessity

Reduce a witness for $M(p)$ to the root $W$ in [the upper proof](../round8/upper.md), preserving $T$ and giving $D_H(W)\equiv p\bmod H(W)$. Take **all first spare nodes** of its hare tree, meaning those having only full strict ancestors. These are disjoint. The remaining leaves are units. At full nodes counts multiply and the binary ratio $D_H/H$ differs from the sum of the child ratios by an integer. This follows from the two full rows in the cut table. Thus $h=H(W)$ and the congruence in (1) holds for this list.

By [the inverse theorem, Section 5](inverse.md), among these entries there are $m\sim t/(2L)$ prime losses, all available, with product $A=p^{1/2+o(1)}$ and $h/A=p^{o(1)}$. The hypothesis for that theorem holds because $\Psi_1(t)=(1/4+o(1))R$. Each individual prime in $A$ is $p^{o(1)}$, since the other $m-1$ distinct primes already have log product at least $\log((m-1)!)\sim t/2$. Every other entry has count at most $h/A$. The spare-node length bound $|V_i|<2h_i$ yields the required size condition.

It remains to control entries that are not tortoise-positive. For each first spare $V$, let $l(V)$ count the complete tortoise lifts inside its interval. A loss has $l(V)=\delta(V)-1$ and $e(V)=0$. For every nonloss we have the stronger inequality
$$
 l(V)\ge\delta(V)+e(V).
$$
Indeed if $e=0$ this is the definition of nonloss. Otherwise $V$ cannot be a tortoise node, nor can the smallest containing node start to its left, since in the latter case removing the terminal maximum gives a positive tortoise child and appending it back as a fresh maximum is positive. The remaining case of the [interval lemma](../round8/upper.md) partitions $V$ into $k$ complete tortoise nodes separated by strict descents. These supply $\delta(V)+k-1$ lifts, and $k-1\ge e(V)$.

There are at most $(1/2+o(1))t/L$ losses in total. Each first spare count greater than one has a prime divisor different from those at the other first spares, and their product is at most $h$. Apply the factorial bound. The balance above the first spares never increases, so the number of lifts outside their intervals is at most
$$
 \delta(W)-\sum_i l(V_i)
 \le \#\{\text{losses}\}-\sum_i e(V_i). \tag{2}
$$
Inside the intervals the total logarithmic contribution is $o(R)$. Indeed the short lifts of length at most $Z$ in [Section 1 of the inverse proof](inverse.md) cost $O(t^{7/4})$ altogether. There are only $O(t/L)$ longer lifts in the entire word by the same proof, and the ones inside the first spares have log length $o(t)$. Each outside lift has log cost at most $\log|W|\le(1/2+o(1))t$ by [stability](../round8/stability.md). Achieving property 1 therefore needs at least $(1/2-o(1))t/L$ outside lifts. Equation (2) proves the remaining condition in (1).

## Sufficiency

We explain how to preserve the congruence while converting every entry with zero tortoise count into a positive one, then use the remaining available entries for independent variation.

**A size bound.** For every nonempty hare-positive word $V$ of length $n$ and multiplicity at most two,
$$
 D_H(V)/H(V)\le 2n+1. \tag{3}
$$
To check this let $F=G^H/z$ as in [the local table](../round8/upper.md). Its coefficients have successive ratios at most $2n$. The property that $c_{j+1}\le Bc_j$ is preserved by coefficient shifts and by addition at a common bound. For products the bounds add, by decreasing a positive index of one factor in each convolution term. The leaves $z,z^2$ have bounds one and two. The full prefactors $z,1+uz^2$ have bounds one and two. A shifted product $S_j(z\prod F_i)$ costs only one beyond the sum of the child bounds. In rows $(2,1)$ and $(2,2)$ the additional summand starting at degree one costs at most two beyond the child sum for transitions starting at positive degree. For the transition from degree zero to one, the new contribution is at most the old constant coefficient since $[u](zF_1)\le[u^2](zF_1)$ and $[u^0](F_1F_2)\le[u](zF_1F_2)$ respectively. This proves the induction, then $G=zF$ gives (3).

**Repair.** The cut identities used below, including their versions for words of zero tortoise count, are [equations (2)–(4) here](../round6/finite.md). For each entry $B$ with $e(B)>0$, first concatenate a higher singleton on the left and append a fresh maximum. This multiplies both series by $z^2$, preserving the order, hare count and binary residue, and gives a unique terminal maximum. For the current word $B$ ending in this unique maximum $v$, take an unused available word $Yv$, identifying precisely the two maxima and using disjoint alphabets below them. Append a fresh maximum $m$ to form $BYvm$.

No positive hare interval crosses the boundary $B\mid Yv$, since an interval crossing it ends below a previous maximum or with separated maxima. Thus the new hare series is the product of the two input hare series. For tortoise, $G^T_{BYv}=G^T_B G^T_Y$ has order $e(B)$ since $T(Y)>0$. Appending $m$ decreases the positive order by exactly one and supplies the next unique maximum. Repeat until the order is zero. The procedure uses exactly $\sum e(V_i)=o(t/L)$ available words. All joins respect the multiplicity cap since each newly identified maximum is unique on both sides. Relative orders of unrelated lower labels can be chosen arbitrarily.

**Independent choices.** We still have $r\sim t/(2L)$ available entries, using the factorial bound for the upper estimate. For these, apply $k_i$ shared wraps as in [the construction](../round8/construction.md). A wrap on $Y_i v_i$ prefixes another copy of $v_i$ and appends a fresh maximum. Each wrap adds two to the hare binary ratio while the tortoise count becomes
$$
 T(V_i)+2k_i T(Y_i).
$$
Indeed the truncated tortoise series multiplies by $z^2$ at each step. For a uniform size estimate discard from independent variation any $h_i>t^2$ and leave that entry unchanged. Only $o(t/L)$ such entries can occur. For if a fixed positive fraction had log count greater than $2L$, the remaining distinct primes would still cost at least the log factorial of their number, giving a total greater than $(1/2+o(1))t$. For the retained entries $H(Y_i)\le h_i$, $|V_i|<2h_i$ by the spare bound, and $T(V_i),T(Y_i)\le(2h_i)^{\log_2 h_i}$ by the balance and tortoise estimates. This is $p^{o(1)}$ uniformly.

Join the repaired components and the unused positive entries on separated alphabets with one fresh maximum per join. Before wraps the hare count is $h$ and the binary ratio is some $d/h$, with $d\equiv p\bmod h$ by (1) since all adjustments were integral. By (3), or by summing the original ratios and the cost of the singleton prefixes, $d/h=p^{o(1)}$. Join a final tight word of parameter $c$. Taking
$$
 c=(p-d)/h-2\sum_i k_i\ge2
$$
whenever the indicated budget permits, the resulting middle word has binary sum $p$ and tortoise count equal to a fixed positive integer times the product of the $r$ variable counts.

Fix $0<\epsilon<1/4$. Choose any multiset of $r$ primes from $[p^{1/2-\epsilon},2p^{1/2-\epsilon}]$ and assign them in sorted order to the variable entries. Choose the least nonnegative $k_i$ making the corresponding variable count divisible by the assigned prime. This works because $2T(Y_i)=p^{o(1)}$ is positive. Each $k_i$ is less than its prime, so the budget holds since $p/h=p^{1/2+o(1)}$. The complementary factors are $p^{o(1)}$. After dividing by the fixed multiplier the multiset is therefore uniquely recoverable. Each product has logarithm at least $(1/2-\epsilon)rt$, and the prime number theorem gives at least
$$
 \exp\big((1/2-\epsilon-o(1))rt\big)
$$
distinct products, allowing for division by $r!$. Let $\epsilon$ decrease to zero after taking the asymptotic lower bound (or use a diagonal sequence of fixed tolerances). This proves the stronger assertion for $\mathcal B_p$. Completion proves property 2, and property 2 implies property 1 by $|\mathcal J_p|\le M(p)+1$ and the upper bound.

The reduction leaves an arithmetic existence problem. Its extra freedom relative to the original single-level formula consists of arbitrary locally feasible binary residues and a small collection of complementary counts with a controlled total tortoise order.
