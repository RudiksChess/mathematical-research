import Graph

namespace Branch
open scoped ComplexConjugate
noncomputable section
variable {X A : Type} [Fintype X] [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
private lemma weightedSquare (g : X → A) (b : X → ℂ) (χ : AddChar A ℂ) :
    ((‖∑ x, b x * χ (g x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, b x * conj (b y) * χ (g x - g y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul]
  ring

private lemma moment2 (g : X → A) (b : X → ℂ) (hb : ∀ x, ‖b x‖ = 1) :
    (∑ χ : AddChar A ℂ, ‖∑ x, b x * χ (g x)‖ ^ 2) ≤
    (Fintype.card A : ℝ) * ∑ x, ∑ y, if g x = g y then (1:ℝ) else 0 := by
  rw [← Complex.norm_of_nonneg (show 0 ≤ ∑ χ : AddChar A ℂ, ‖∑ x, b x * χ (g x)‖ ^ 2 by positivity)]
  simp only [Complex.ofReal_sum, weightedSquare, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  by_cases h : g x = g y
  · simp [h,hb]
  · simp [h,sub_eq_zero.not.mpr h]

theorem moment4 (f : X → A) (b : X → ℂ) (hb : ∀ x, ‖b x‖ = 1) :
    (∑ χ : AddChar A ℂ, ‖∑ x, b x * χ (f x)‖ ^ 4) ≤
      (Fintype.card A : ℝ) * (energy f : ℝ) := by
  let g : X × X → A := fun x => f x.1 + f x.2
  let d : X × X → ℂ := fun x => b x.1 * b x.2
  have he : ∀ χ : AddChar A ℂ, (∑ x, d x * χ (g x)) = (∑ x, b x * χ (f x)) ^ 2 := by
    intro χ
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    dsimp [d,g]
    rw [AddChar.map_add_eq_mul]
    ring
  have h := moment2 g d (by intro x; simp [d,hb])
  simp only [he,norm_pow,← pow_mul] at h
  simpa only [energy,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Fintype.sum_prod_type,g] using h
end
end Branch
