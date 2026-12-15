# How growing repetitions change the common-input spectrum

Working proof for review. The argument applies uniformly along **every**
integer sequence $k=k(n)\ge1$ as the alphabet size $n$ tends to infinity.
Logarithms are natural except for the indicated base two.

Let $A_j=(kj)!/(k!)^j$, including $A_0=1$. On the $A_n$ words with
$k$ copies of each of $n$ ordered letters, put
$$
 C(w)=\#\{x:\mathsf H(x)=\mathsf T(x)=w\},\qquad
 S_q(n,k)=\sum_{C(w)>0} C(w)^q.
$$
At $q=0$ this counts common-input targets. At $q=1$ it counts agreeing
inputs. Write $L_q$ for the ordinary permutation rate of the normalized
moment in [theorem.md](../theorem.md). Set
$$
 d=\lceil\log_2 k\rceil,\quad m=\min(d,n),\quad
 \ell=n-m,\quad N=kn,\quad R=k\ell .
$$

**Claim.** For each fixed real $q\ge0$,
$$
 \log S_q(n,k)=\log A_\ell+ R\log L_q + o(N). \tag{1}
$$
For $q=1$ the error is $O(k\log(n+1))$. This result concerns the pure
common-input statistic. It makes no general claim about products of
the separate counts when $k$ grows quickly.

## Consequences

For $P_{n,k}=S_1(n,k)/A_n$ and $k\to\infty$,
$$
 \log P_{n,k}\sim -km\log n .
$$
In particular, if $\log k\cdot\log n/n\to c\in[0,\infty]$, then
$$
 (S_q(n,k)/A_n)^{1/N}\longrightarrow L_q\exp(-c/\log 2),
$$
with the right side zero at infinity. In contrast, each separate map
retains $L_q$ for all these sequences by [transfer.md](../transfer.md),
since $k/N=1/n$. Thus the limiting penalty for agreement in the critical
range is independent of the moment order. The relation for $q=1$ does
not replace the [sharper fixed-k formula](../agreement.md).

Indeed Stirling's formula gives
$\log(A_n/A_\ell)=km\log n+k\ell\log(n/\ell)+O(m\log(k+1)+\log(N+1))$
with the second term zero when $\ell=0$. That term lies in $[0,km]$.
For finite $c$ we have $m=o(n)$, and for $c=\infty$ the first term
divided by $N$ diverges. Also $L_1=1$.

## Step 1. Trim off the largest letters

Use the [descending insertion criterion](../agreement.md). A surviving
upper word has free gaps into which letters smaller than the entire word
may be inserted. Starting with one gap, inserting a class in $g$ free
gaps increases their number by $g$. Hence after $j$ classes there are at
most $2^j$ free gaps. There are at most
$$
 U=\prod_{j=0}^{m-1}\binom{k+2^j-1}{2^j-1}=\exp(O(k))
$$
possible agreeing upper words on the largest $m$ classes. For the bound,
use $\binom{k+r-1}{r-1}\le(e(k+r)/r)^r$ with $r=2^j$ and sum
$O(2^j(1+d-j))$ over $j<d$. When $k=1$ the empty upper word suffices.

Each such word has $f\le 2^m\le 2k$ free gaps. Fix their lengths, summing
to $R$. There are at most $\binom{R+2k}{2k}=\exp(O(k\log(n+1)))$ choices.
An upper word and a vector of lengths together define a **template**.
Let $D$ be the number of templates, so $\log D=o(N)$.

In a fixed template the lower inputs must agree within each gap and this
is sufficient. Indeed a nonempty upper node of maximum $z$ and multiplicity
$r$ there has input $a z b z^{r-1}$ and common output consisting of the two
child outputs in order followed by $z^r$. Its free gaps are exactly those
in the two children, counting an empty child as one gap. Iterating proves
that the output intervals occupied by lower words are fixed, disjoint,
and recoverable from the template. This applies even when one lower class
is scattered across different intervals.

If $y_1,\ldots,y_f$ are the prescribed lower outputs, the contribution
of this template to the common count is $\prod_i C(y_i)$, defining $C$
on arbitrary smaller words and $C(\epsilon)=1$. The sum of its positive
$q$th powers is therefore
$$
 B_q=\sum_{y}\phi_q\left(\prod_i C(y_i)\right),
$$
where $y$ runs over $A_\ell$ arrangements cut at the given lengths and
$\phi_q(x)=x^q$ for $x>0$, $\phi_q(0)=0$. A target can receive contributions from different templates.
By subadditivity for $q\le1$ (union bound at zero) and convexity for $q>1$,
$$
 \max B_q\le S_q\le D^{\max(1,q)}\max B_q. \tag{2}
$$

## Step 2. A direct check of the probability scale

The upper bound $S_1\le D A_\ell$ is immediate. When $m=d$ fill all
available gaps at the first $d$ steps, attaining $2^d\ge k$ free gaps.
For every later class use $k$ distinct free gaps. With $j$ later classes
already placed this gives at least $\binom{(j+1)k}{k}$ choices. Their
product is $A_\ell$. If $m=n<d$ one agreeing word suffices. This proves
the stated error bound at $q=1$.

## Step 3. Upper bound for all moments by additional separators

First suppose $\ell\to\infty$. For a template write $a=f-1$ and introduce
$a$ *distinct* letters larger than the lower alphabet. Among their $a!$
orders at least $a!/4^a$ have one fixed maximum-tree shape. Its $f$
external slots have a fixed inorder. Insert the lower input words into
these slots with the template lengths. Under hare alone each slot emits
its output in a known interval. The remaining separator postorder recovers
the separator input since its shape is fixed. Hence all choices of separator
order and tuple of lower outputs produce distinct targets. Their hare
counts dominate the corresponding products of common counts. Consequently
$$
 B_q\frac{a!}{4^a}\le
 A_\ell\binom{R+a}a a!\, M_{\mathsf H,q}(\text{lower multiset plus separators}).
$$
The maximum multiplicity divided by $R+a$ is at most $1/\ell$. The comparison
in [transfer.md](../transfer.md) therefore applies, even to the sequence of
maximizing templates. The two extra factors $4^a$ and $\binom{R+a}a$ cost
$O(k\log(\ell+1))$ in the logarithm. This gives
$\log S_q\le \log A_\ell+R\log L_q+o(N)$.

## Step 4. Matching lower bound

Use the same top $d$ levels with $2^d$ free gaps. Keep $k$ of these as boxes,
leaving any others empty. Fix an integer $b\ge1$ and take the largest
$j=\lceil\ell/(b+1)\rceil$ **lower** classes as intermediates. Put one
copy of each in each box, in arbitrary order. A fixed tuple of box tree
shapes occurs for at least $(j!)^k4^{-kj}$ lists, since each has at most
$4^j$ shapes. Both maps use the same shape inside each box.

The $k(j+1)$ slots in these box trees can accommodate
$g=\lfloor k(\ell-j)/b\rfloor\le kj$ slots of length $b$, one more
of the remaining length, and the rest empty. Assign these lengths once.
Insert the smallest letters into these slots, requiring agreement in each.
Outputs recover each box order from its shape and every slot output from
its known position. Counts multiply as lower bounds.

Average over the $A_{\ell-j}$ lower target arrangements in the slots.
Given slot contents as multisets the slot words are independent uniform.
The expected number of full slots with any repeat is at most
$g\binom b2(k-1)/(k(\ell-j)-1)=O_b(k)$ for large $\ell$.
By Markov at least half the arrangements have $O_b(k)$ such slots.
A repeat-free slot contributes the ordinary permutation moment $P_q(b)$.
Each exceptional slot contributes at least $1/b!$ since a sorted word
maps to itself. Thus
$$
 S_q\ge (j!)^k4^{-kj} A_{\ell-j} P_q(b)^g e^{-O_{b,q}(k)}.
$$
As $A_\ell=\binom R{kj}A_j A_{\ell-j}$ and
$(j!)^k/A_j=(j!)^k(k!)^j/(kj)!\ge e^{-kj}$ (use the multinomial
bound $(kj)!/(j!)^k\le k^{kj}$), division and logs give
$$
 \liminf\frac{\log(S_q/A_\ell)}R\ge
 \frac{\log P_q(b)-\log4-1}{b+1}-h_{\rm bin}(1/(b+1)),
$$
where $h_{\rm bin}$ is the binary entropy in nats. Send $b\to\infty$
and use the permutation limit. This proves (1) when $\ell\to\infty$.

Finally if $\ell$ is bounded, $1\le S_q\le D^{\max(1,q)}A_\ell 4^{qR}$
by (2) and the Catalan bound within slots. Here $R=O(k)$ and
$\log A_\ell\le R\log(\ell+1)=O(k)$, hence (1) again. Every subsequence
has a further subsequence with $\ell$ bounded or tending to infinity.
