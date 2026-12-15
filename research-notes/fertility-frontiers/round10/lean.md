# Finite transfer on actual words in Lean

[Transfer.lean](Transfer.lean) proves the finite repair, variation, and completion steps of [the transfer argument](../round9/transfer.md). Its main theorem, `Threshold.Transfer.transfer`, produces `Joint.Realizes n t`. This means there exists **one nonempty word** having every multiplicity exactly two, with exactly $n$ hare preimages and $t$ tortoise preimages. The file imports the [round-seven lift lemmas](../round7/Lifts.lean).

## Input and conclusion

Use $H,T$ for the two scores, $D=D_H$ for the hare binary cut sum, and $C_j^T$ for cuts into $j+1$ possibly empty factors. A `Ticket` is a word $Yv$ with nonempty $Y$ below the unique terminal maximum $v$, each multiplicity at most two, $H(Yv)>0$, and $T(Y)>0$. In the original transfer argument one also has $H(Y)>0$. The constructor `Ticket.ofPositive` derives the required hare positivity from this stronger assumption.

The inputs are two lists.

* Each fixed `Component` supplies a nonempty word $B$ of multiplicity at most two with $H(B)>0$, and a list of $e$ tickets assigned to it. Its field `lead` proves $C_j^T(B)=0$ for $j<e$ and $C_e^T(B)=p_B>0$. Thus each zero-tortoise component spends precisely its cut order in tickets. A positive component can use the empty list.
* Each remaining ticket $Y_i v_i$ is paired with its own nonnegative wrap count $k_i$. The labels in the input words may overlap arbitrarily.

Form the multiset of original words consisting of every $B$ and every ticket word, assigned or remaining, counted with its list multiplicity. For this list $(V_i)$ define
$$
 h=\prod_i H(V_i),\qquad d=\sum_i D(V_i)\prod_{j\ne i}H(V_j).
$$
The Lean definitions `modulus` and `offset` compute these by the product rule, combining two pairs as $(a,b),(a',b')\mapsto(aa',ab'+ba')$. Both are independent of the numerical wrap counts. Let $s$ be the number of fixed components and
$$
 b=2(s+1)+2\sum_i k_i .
$$
The first term pays for a strict two-letter preparation of **every** fixed word and one auxiliary singleton for the empty-list base case. This is a sufficient budget. It need not be minimal.

The theorem assumes
$$
 n\equiv d\pmod h,\qquad d+h(b+2)\le n .
$$
Then the second count realized at $n$ is
$$
 t=
 \prod_B\left(p_B\prod_{Yv\text{ assigned to }B}T(Y)\right)
 \prod_{i\text{ remaining}}\left(T(Y_i v_i)+2k_iT(Y_i)\right).
$$
The theorem `output_pos` gives $t>0$. The more explicit `transfer_formula` takes a padding parameter $c\ge2$ and realizes the first count $d+h(b+c)$.

## What Lean checks

1. **Relabeling.** The proof of `up_score` maps the actual lists of preimages under a strictly increasing shift and proves surjectivity onto the new list using totality and functionality of a pass. Theorems `up_series` and `retag` preserve the weak cut coefficients under a shift or a change of fresh terminal maximum.
2. **One repair.** Suppose the current word is $Av$, with $A$ below $v$, and the next ticket is $Yu$. Translate $Y$ by $v$ and replace both terminal maxima by $v+u$. The new word is $A(v+u)(Y+v)(v+u)(v+u+1)$, where each parenthesized number is a letter. The proof uses a disjoint interval for the translated labels. The shared maximum occurs twice and the final letter is fresh. The theorem `attach_hare` gives convolution at every order, and `attach_tortoise` takes a positive cut order $j+1$ to $j$ while multiplying its leading coefficient by $T(Y)$.
3. **Repeated repair.** Theorem `consume` accepts any list up to the current order. Theorem `repair` handles a general initial word $B$, including the preparation step. With tickets $V_i$ exhausting the order, the repaired word has length $|B|+2+\sum_i(|V_i|+1)$, positive counts under both maps and the original multiplicity cap. Its hare binary cut sum is the product-rule value plus twice its hare count.
4. **Independent variation.** Theorem `stretch` proves the exact length and the change of both counts and the hare binary cut sum under an arbitrary number of shared wraps. Theorem `Built.vary` combines every requested wrap count on one middle word.
5. **Joining and completion.** Theorems `Built.join`, `assemble`, `Built.pad`, and `Built.complete` join separated words, supply the final tight padding, and use the pinned joint construction to complete the singleton labels. The last arithmetic step extracts a suitable integer $c$ from the two hypotheses above.

This formalization starts with the assignment of tickets and the supplied leading cut data. It does not extract those data from an extremal witness, prove the inverse estimates, choose primes for the independent variations, or prove the asymptotic equivalence. Those parts of the transfer argument remain written mathematics.

## Reproduction

Run `bash verify-lean.sh` in this directory. The [script](verify-lean.sh) archives the source of [joint-fertility at 978bf0b](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77) and [stack-sorting-fertility at ef4b10c](https://github.com/RudiksChess/stack-sorting-fertility/tree/ef4b10c9fc8605f5471339567969b3abc9f3d580) from local Git objects. By default it uses a sibling `joint-fertility` checkout and its Lake dependency under `.lake/packages/uniform_fertility`. The environment variables `JOINT_ROOT` and `UNIFORM_ROOT` override those paths.

The script builds the pinned sources, the three round-seven modules `Series`, `Leading`, `Lifts`, and `Transfer` in a fresh temporary directory with warnings treated as errors. The [recorded Lean 4.29.0 run](lean.txt) passed 13 axiom audits, with only `propext`, `Classical.choice`, and `Quot.sound`.
