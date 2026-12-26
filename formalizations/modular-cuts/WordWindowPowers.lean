import WordWindow

/-! The distinction between the size of a single fertility spectrum and
the score for windows can grow with the endpoint. Only the optimization,
not the proposed asymptotic interpretation of the score, is proved here. -/
namespace WordWindow
open GapSearch GapBudget

theorem comparison {h : ℕ} (hh : 0 < h) :
    2*optimum h ≤ κ h ∧ κ h ≤ 2*optimum h + (Ω h-2) := by
  have ho := optimum_spec hh
  constructor
  · obtain ⟨gs,hf,he⟩ := ho.1
    have hu := score_le hh hf
    by_cases hz : gs = []
    · subst gs; simp at he; omega
    · rw [score,if_neg hz] at hu
      omega
  · apply (κ_le hh _).mpr
    intro gs hf
    have := ho.2 gs hf
    unfold score
    split <;> omega

theorem zero_iff {h : ℕ} (hh : 0 < h) : κ h = 0 ↔ optimum h = 0 := by
  refine ⟨fun _ => by have := (comparison hh).1; omega,fun he => ?_⟩
  apply Nat.eq_zero_of_le_zero
  apply (κ_le hh _).mpr
  intro gs hf
  have hu := (optimum_spec hh).2 gs hf
  have hz := List.length_eq_zero_iff.mp (by omega : gs.length=0)
  simp [score,hz]

theorem power_omega (r : ℕ) : Ω (3^r) = r := by
  induction r with
  | zero => exact GapSchedule.factors.one
  | succ r ih =>
    rw [pow_succ,GapSchedule.factors.mul _ _ (Nat.pow_pos (by decide)) (by decide),ih,
      show Ω 3 = 1 by decide +kernel]

theorem threes {r : ℕ} (hr : 2 ≤ r) : κ (3^r) = 3*r - 2 := by
  have hp : 0 < 3^r := Nat.pow_pos (by decide)
  rw [power_witness hp (by omega : 0 < r) (dvd_refl _)
    (upper hp (by rw [pow_succ]; omega)),power_omega]
  omega

theorem twice_threes {r : ℕ} (hr : 1 ≤ r) : κ (2*3^r) = 3*r - 1 := by
  have hp : 0 < 3^r := Nat.pow_pos (by decide)
  have hq : 0 < 2*3^r := by omega
  rw [power_witness hq hr (dvd_mul_left _ _) (upper hq (by rw [pow_succ]; omega)),
    GapSchedule.factors.mul 2 _ (by decide) hp,power_omega,show Ω 2 = 1 by decide +kernel]
  omega

end WordWindow
#print axioms WordWindow.comparison
#print axioms WordWindow.zero_iff
#print axioms WordWindow.threes
#print axioms WordWindow.twice_threes
