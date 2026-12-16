# Removing the lift sum at a shared prime

**Rudik Rompich · exact identity**

The signed [near-pair test](pairs.md) has a version that is easier to implement. One can use **all** numerators in (1) of that note, with the same restrictions on the denominators. The two little-oh tests are equivalent. Indeed, for each choice of active positions the full and retained polynomials differ in weighted norm by $o(M/\sqrt{\log X})$. The paired terms excluded by the denominator restrictions are negligible for both choices by Sections 2–4 there. The sum over the six choices of squared norms is therefore small for one version if and only if it is small for the other. This does not assert smallness of the cross term with the removed part in isolation before controlling either norm.

Take the full version with five active factors and exactly one shared prime $h$. Write $q=hA$, $q'=hB$, so $h,A,B$ are pairwise coprime. For an integer $0<|k|<hAB/X$ the kernel difference is $k/(hAB)$. The numerator pair must satisfy
$$
 tB-t'A\equiv k\pmod{hAB}.
$$
If $(k,AB)>1$ there are no primitive solutions. Otherwise $t\equiv k\bar B\bmod A$ and $t'\equiv-k\bar A\bmod B$ already ensure primitivity away from $h$. Here and below a bar indicates inversion in the modulus of the expression. The $h$ remaining choices before imposing primitivity at $h$ correspond exactly to $(x,y)\in\mathbb F_h^2$ with $Bx-Ay=k$, by CRT applied to $t,t'$.

Put $U_h(x)=\sum_{d\in D_h}e(xd/h)$ and $L_h=|D_h|$. For $m=A,B$ let $P_m(t)=\prod_{l\mid m,\ l\ {\rm prime}} U_l(-t)$. At this $k$, sum the products of Fourier coefficients over all primitive lifts. The result is
$$
 \frac{P_A(k\bar B)\overline{P_B(-k\bar A)}}{h^2AB}\ W_h(A,B;k),
$$
where
$$
 \begin{aligned}
 W_h(A,B;k)
 &=h\!\!\sum_{\substack{d,d'\in D_h\\Ad=Bd'\bmod h}}
             e(-k\bar B d/h)\\
 &\quad-L_h U_h(-k\bar A)-L_h U_h(-k\bar B)
       +\mathbf 1_{h\mid k}L_h^2 .
 \end{aligned}
$$
The external triangular weight and the phase $e(Nk/(hAB))$ of the near-pair test remain unchanged.

To prove this, first sum $U_h(-x)U_h(y)$ over the entire line $x=\bar B(k+Ay)$. Summing over $y$ forces $Ad=Bd'$ and gives the first term. Primitivity excludes $x=0$ and $y=0$, producing the next two terms. The point $(0,0)$ has been subtracted twice precisely when $h\mid k$. Thus just counting compatible labels in the first line misses three corrections. In particular if $h\mid k$ the whole factor is $h\#\{Ad=Bd'\}-L_h^2$, which can be negative.

Two useful checks follow immediately. First, $\sum_{k\bmod h} W_h=L_h^2$, since the labels are units and only the last term survives summation. Second, even for a singleton label set and $A\not\equiv B\bmod h$, the two negative terms need not vanish. The [integer test](shared.py) compares the two formulas as formal sums of roots of unity modulo the single relation $1+\zeta_h+\cdots+\zeta_h^{h-1}=0$. All residue classes of $k$ are tested, including zero.

The first term can be computed in $O(L_h)$ membership queries using the map $d\mapsto A\bar B d$. The formula removes the enumeration of $h$ lifts at each determinant for the full version. The coefficients $P_A,P_B$ and the kernel vary with $k$. The mean of $W_h$ alone therefore does not prove the required cancellation.
