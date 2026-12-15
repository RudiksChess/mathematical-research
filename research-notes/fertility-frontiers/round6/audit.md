# Audit of the double-occurrence prime argument

The reference version is the [prime-rows manuscript](../../../publications/prime-rows/main.tex)
at repository commit 2e7fae1, especially Section 4, labelled
"Passing a prime count through a boundary." I found no counterexample
or gap in the reduction under its stated global cap of two copies.
The argument below gives a second route to the proposition. The audit
does not certify the manuscript's growth theorem or a priority claim.

## An independent replacement for the crossing induction

Suppose $W=Xmm$ is double-occurrence with $H(W)=p$ prime and
$T(W)=t>1$. If $v_H(X)\le1$, $X$ has at most two hare blocks, giving
the root alternative. Otherwise $v_H(X)=2$ by positivity. The
[minimum-cut proof](finite.md) gives $v_T(X)=1$ and equality in
(6) since $\Omega(p)=1$. In (7) there is exactly one interval
$Bv^b$ with $C_b^H(B)=p$ and $T(B)=t$. Every interval entered into
the list by the proof of (7) has an earlier copy of its last letter,
immediately preceding $B$. Hence the global cap forces $b=1$.
We have $v_H(B)<1$, so $H(B)>0$ and $D_H(B)=p$. This is precisely
the middle alternative, preserving the second count. The argument
needs neither the prefix exclusion nor the simultaneous induction
on the length of the prime child.

In fact assertion 2 of the crossing lemma itself follows the same
way. For a unit $F$ and prime child $Q$ with $H(FQ)=0$, the split
$F|Q$ is the unique minimum hare split by overlap closure, so
$v_H(FQ)=1,\lambda_H(FQ)=p$. If $T(FQ)>1$, then $v_T(FQ)=0$.
Apply (7) to $FQ$ and use the cap again.

## Checks on the original argument

* The larger word in each recursive call must still obey the cap,
  including the prefix $P$. In the spare-slot case with equal maxima
  this forces the final run length to be one. The copy in $F$ is
  its last letter and there can be no further copy in $P$. The
  separated maximum factorization really does apply.
* In the full-slot case an admissible $FB_1$ would overlap the
  admissible $Q$ in $B_1$, contradicting $H(FQ)=0$. This explains
  the first descent and ensures that recursive calls on a predecessor
  and the shorter prime child satisfy the crossing hypotheses.
* At a terminal run, a previous maximum in the prefixed word can
  delete binary tortoise cuts. The argument only excludes cuts or
  evaluates a surviving positive cut. The cap excludes a previous
  maximum entirely if the appended run has length two. Treating
  unrestricted binary cuts as an equality in both cases would be
  unjustified.
* In the last-child-prime case $Y|GS$ the part $Y$ is nonempty,
  since the full-slot case has at least two children plus $F$.
  A cut before this boundary has a nonempty suffix descending into
  $G$, and a cut after it leaves a forbidden prefix. With a unit
  last child the boundary immediately before that child is forced
  instead. Each surviving outside factor is a unit of tortoise
  count one, so the second count does survive the descent.

The place where the cap matters is particularly clear in the
replacement proof. Without it one can conclude only that the prime
is a weak-cut coefficient of order $b$, which may exceed one. For instance $X=3\,112\,33$
has $(v_H,v_T)=(1,0)$ and $(\lambda_H,\lambda_T)=(19,3)$. The
interval entered by (7) has $B=112$ and $b=2$. Here
$C_2^H(112)=19$ while $D_H(112)=9$. This shows why the extracted
coefficient can change order. It does not exclude another binary
realization elsewhere.

## Finite replay

[The audit script](audit.py) builds both histograms by forward stacks
on all rank-normalized words through length eight with no letter
appearing more than twice. It checks every applicable prefix of
every admissible triple $(P,F,Q)$ for assertion 1 and searches inside
$Q$ for a suitable middle interval whenever assertion 2 applies.
The search inside $Q$ is a stronger location test than the stated
existence conclusion. [Counts](audit.tsv) include 425,062 targets,
9,505 eligible pairs, 118,686 prefix tests and 776 middle reductions
with $T(FQ)>1$. Prefix tests count contexts, so a prefix can be
tested multiple times. No failures occurred. This finite test cannot
establish either assertion for unbounded lengths.
