import Mathlib.Tactic.Linarith

/-! Linear inequalities for the nonempty-cut expansion.
D,E,F are the weak cuts into two, three and four pieces.
The word identities giving these hypotheses are external. -/
namespace Typical.Ratios

variable {h d e f a b c : ℤ}

/-- Initial single lift, strengthened single lift, double lift and
the ratio needed for the two stages of a double lift. -/
theorem estimates (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d = 2*h+a) (he : e = 3*h+3*a+b) (hf : f = 4*h+6*a+4*b+c) :
    5*d ≤ 2*(d+e) ∧
    (5*h ≤ 2*d → 14*d ≤ 5*(d+e)) ∧
    3*e ≤ d+e+f ∧
    (5*h ≤ 2*d → 9*d ≤ 5*e) ∧
    (3*h ≤ d → 2*d ≤ e) := by
  constructor
  · linarith
  constructor
  · intro h₁; linarith
  constructor
  · linarith
  constructor
  · intro h₂; linarith
  · intro h₃; linarith

/-- At a (2,2) root the product of its two blocks has a z^4 prefactor. -/
theorem two_blocks (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d = 4*h+a) (he : e = 10*h+5*a+b) :
    10*(d-h) ≤ 3*e := by
  linarith

/-- A local comparison for a collection of spare children and padding.
m10 represents ten times the lower bound on the count ratio. -/
theorem padding {d q n j m10 : ℤ} (hqd : q ≤ d)
    (hj : 4*j ≤ 2*d+n) (hm : m10 = 25*q+28*(d-q)+10*n-10*j) :
    80*d+30*n ≤ 4*m10 := by
  linarith

end Typical.Ratios

#print axioms Typical.Ratios.estimates
#print axioms Typical.Ratios.two_blocks
#print axioms Typical.Ratios.padding
