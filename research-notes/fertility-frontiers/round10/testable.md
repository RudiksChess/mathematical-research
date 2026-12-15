# Two conjectures for the smaller family

This experiment concerns the restricted paths of round 10, residues.py. Their initial polynomial is L(z^k) for k ≥ 2 or L(K z^k) for k ≥ 3. Continue with ordinary shifts s = 0 or s ≥ 2 and doubled shifts s ≥ 1. No extra side factors occur. Include paths with H ≤ y, counting the initial operation as part of the history. Write P for the number of paths, U for those with gcd(H,D) = 1, and C for the number of unordered pairs of different surviving paths with the same (H, D mod H).

**Proposed lower bound for paths.** P(y) ≫ y^(57/50). Start at L(z²) and use the weights in Section 3 of round 10, polynomials.md, restricted to empty side products and shifts through 96. With z = 20/19, the weight of one step is w = (20z + d z²/20) z^s for d = 0,1. The sum of w^(-57/50) is at least 1.02622824. The short Python certificate below uses integer arithmetic.

```python
from fractions import Fraction
z = Fraction(20,19)
def lower(w):
    a,b = 0,10**8
    while b-a > 1:
        m = (a+b)//2
        if m**50*w.numerator**57 <= 10**400*w.denominator**57:
            a = m
        else:
            b = m
    return a
assert sum(lower((20*z+d*z*z/20)*z**s)
           for d in (0,1) for s in range(97)
           if s>=d and (d or s!=1)) == 102622824
```

To see why the sum suffices, evaluate the series at u = 1/20. Each step increases its value by a factor at most w, and the value dominates H. Give the steps probabilities proportional to w^(-57/50). Stop at the first weight product above y divided by the initial evaluation and the largest weight. All individual weights exceed one. Every path stopped this way has H ≤ y and probability O(y^(-57/50)), giving the path bound. This counts histories, so no polynomial decoding hypothesis is needed.

**Two guesses.** For this specific family, U ≫ P and C = O(y). At y = 131,072, U/P is approximately 52.44% and C/y is approximately 0.613. Neither asymptotic claim follows from those numbers. The power estimate for paths is for a subset, while the two guesses concern the entire restricted census.

**Why they would suffice.** If n paths give the same record, merging them loses n−1 entries, at most n(n−1)/2. Thus the number of distinct records is at least U−C. The two guesses together imply ≫ y^(57/50) distinct records. Each contributes at least 1/y, so W(y) ≫ y^(7/50). The growth criterion in round 10, residues.md would remove the iterated-logarithm loss on typical prime rows. Even U ≥ P y^(-o(1)) and C ≤ y^(1+o(1)) would suffice.

**Check.** Build growth.cpp with its header command and run ./growth. The columns in growth.csv contain C implicitly as (sum_squares − unit_paths)/2. All ten published round-ten census checkpoints through 16,384 agree to their displayed precision. The three larger cutoffs are additional exploratory calculations.
