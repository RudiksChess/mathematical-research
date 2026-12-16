import Complete

/-! Spell out the target without using any definitions from the
Quarter namespace. Both preimage counts must use the same word. -/
open Filter Fertility

theorem prime_row_challenge :
    let J := fun p : ℕ => {z : ℕ | ∃ w : Word,
      w ≠ [] ∧ (∀ x, w.count x = 0 ∨ w.count x = 2) ∧
      Counts (fun u => run Mode.hare u = w) p ∧
      Counts (fun u => run Mode.tortoise u = w) z}
    let R := fun p : ℕ => (Real.log (p : ℝ))^2 / Real.log (Real.log (p : ℝ))
    let F := atTop ⊓ principal {p : ℕ | Nat.Prime p}
    limsup (fun p => Real.log ((sSup (J p) : ℕ) : ℝ) / R p) F = 1/4 ∧
    limsup (fun p => Real.log ((J p).ncard : ℝ) / R p) F = 1/4 :=
  Quarter.quarter

#check prime_row_challenge
#print axioms prime_row_challenge
