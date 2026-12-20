import Moment

/-! Orthogonality counts ordered seven-term representations. -/
namespace Branch
open scoped BigOperators
noncomputable section
open Finset

variable {X A : Type} [Fintype X] [AddCommGroup A] [Fintype A] [DecidableEq A]

def reps (f : X → A) (t : A) :=
  (univ.filter (fun x : Fin 7 → X => ∑ i, f (x i) = t)).card

omit [DecidableEq A] [Fintype X] [Fintype A] in
private lemma charSum (ψ : AddChar A ℂ) (f : X → A) (x : Fin 7 → X) (s : Finset (Fin 7)) :
    ψ (∑ i ∈ s, f (x i)) = ∏ i ∈ s, ψ (f (x i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

private lemma count_id (f : X → A) (t : A) :
    ∑ ψ : AddChar A ℂ, (∑ x, ψ (f x))^7 * ψ (-t) =
       (Fintype.card A : ℂ) * reps f t := by
  have hf : ∀ ψ : AddChar A ℂ, (∑ x, ψ (f x))^7 * ψ (-t) =
      ∑ x : Fin 7 → X, ψ ((∑ i, f (x i)) - t) := by
    intro ψ
    have aux := Fintype.prod_sum (κ := fun _ : Fin 7 => X)
      (fun _ x => ψ (f x))
    simp only [prod_const,card_univ,Fintype.card_fin] at aux
    rw [aux,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,charSum]
  simp_rw [hf]
  rw [sum_comm]
  simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, reps, card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,mul_sum,mul_ite,mul_one,mul_zero]

theorem count_bound (f : X → A) (t : A) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ ψ : AddChar A ℂ, ψ ≠ 0 → ‖∑ x, ψ (f x)‖ ≤ a) :
    (Fintype.card X : ℝ)^7 ≤ (Fintype.card A : ℝ)*reps f t +
      a^3*((Fintype.card A : ℝ)*energy f) := by
  classical
  let g : AddChar A ℂ → ℂ := fun ψ => (∑ x, ψ (f x))^7 * ψ (-t)
  let D : Finset (AddChar A ℂ) := univ.erase 0
  have zero : g 0 = (Fintype.card X : ℂ)^7 := by simp [g]
  have aux : g 0 = (Fintype.card A : ℂ)*reps f t - ∑ ψ ∈ D, g ψ := by
    have e := sum_erase_add univ g (mem_univ 0)
    change ∑ ψ ∈ D, g ψ + g 0 = _ at e
    rw [eq_sub_iff_add_eq, add_comm, e]
    exact count_id f t
  have hm := moment4 f (fun _ => 1) (fun _ => norm_one)
  simp only [one_mul] at hm
  have bound : ‖∑ ψ ∈ D, g ψ‖ ≤ a^3*((Fintype.card A : ℝ)*energy f) := by
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ ψ ∈ D, a^3 * ‖∑ x, ψ (f x)‖^4 := by
        apply sum_le_sum
        intro ψ h
        simp only [g,norm_mul,norm_pow,AddChar.norm_apply,mul_one]
        rw [show 7 = 3 + 4 from rfl,pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hs ψ (mem_erase.mp h).1) _) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ D) (by intros; positivity)).trans hm)
          (by positivity)
  have b := (norm_sub_le ((Fintype.card A : ℂ)*reps f t) (∑ ψ ∈ D, g ψ))
  rw [← aux,zero,norm_pow,Complex.norm_natCast,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at b
  exact b.trans (add_le_add_right bound _)
end
end Branch
