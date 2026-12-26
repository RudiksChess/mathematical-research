import WordEvalConv
import WordNormalize

/-! Scalar estimates for a separated maximum at positive evaluation scale.
For a terminal pair, the crossing coefficient n+1 is absorbed by n*u^6.
For a short gap, the crossing and the separating parts use a common bound. -/
namespace WordEvalGap
open GapSearch WordUpper WordMass WordEval

private theorem pair_factor {n : Nat} (hn : 0 < n) :
    1+(n:ℚ) ≤ (u n)^6*(n:ℚ) := by
  have h : 0 < (n:ℚ) := by exact_mod_cast hn
  have e : 1+(n:ℚ) = u n * n := by
    rw [u,add_mul,one_mul,div_mul_cancel₀ _ h.ne',add_comm]
  rw [e]
  apply mul_le_mul_of_nonneg_right _ h.le
  simpa only [pow_one] using (pow_le_pow_right₀ (u_one n) (by decide : 1 ≤ 6))

theorem full {n : Nat} (hn : 0<n) {A B : Word} {x b : Nat}
    (ha : ∀ a ∈ A, a ≤ x) (hne : B ≠ []) (hb : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hc : (gap A B x b).count x ≤ 3)
    (hF : E n (B++List.replicate b x) ≤ (u n)^(3*b)*(n:ℚ)^b*E n B) :
    E n (gap A B x b) ≤ (b:ℚ)*(u n)^(3*b)*(n:ℚ)^b * (E n (A++[x])*E n B) / n := by
  have h : 0 < (n:ℚ) := by exact_mod_cast hn
  have hy := E_nonneg n (A++[x])
  have hu := u_one n
  apply (WordEval.separated hn ha hne hb hlo hi hc).trans
  apply le_trans (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF hy) h.le) _)
  rcases (show b=1 ∨ b=2 by omega) with rfl|rfl
  · norm_num
    exact le_of_eq (by ring)
  · have hc' := mul_le_mul (WordEval.fert_le n hne) (pair_factor hn) (by positivity) (E_nonneg n B)
    have hc'' := mul_le_mul_of_nonneg_right hc' hy
    norm_num
    apply le_trans (add_le_add_right hc'' _)
    apply le_of_eq
    field_simp
    ring


theorem passive {n L0 : Nat} (hn : 0<n) {A B : Word} {x b : Nat}
    (ha : ∀ a ∈ A, a ≤ x) (hne : B ≠ []) (hb : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hc : (gap A B x b).count x ≤ 3)
    (hS : E n (B++List.replicate b x) ≤ ↑L0) (_hB : E n B ≤ ↑L0)
    (hpass : b=1 ∨ fertility 2 B=0) :
    E n (gap A B x b) ≤ ↑(2*L0 : Nat)*E n (A++[x]) / n := by
  apply (WordEval.separated hn ha hne hb hlo hi hc).trans
  have he : (if b=2 then (fertility 2 B:ℚ)*(1+n)*E n (A++[x]) else 0) = 0 := by
    rcases hpass with rfl|he
    · simp
    · simp [he]
  rw [he,add_zero,mul_comm (E n (A++[x]))]
  have ht : (L0:ℚ) ≤ ↑(2*L0 : Nat) := by exact_mod_cast (show L0 ≤ 2*L0 by omega)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hS.trans ht) (E_nonneg _ _)) (Nat.cast_nonneg _)

theorem active {n L0 : Nat} (hn : 0<n) {A B : Word} {x : Nat}
    (ha : ∀ a ∈ A, a ≤ x) (hne : B ≠ []) (hb : Below x B)
    (hc : (gap A B x 2).count x ≤ 3)
    (hS : E n (B++List.replicate 2 x) ≤ ↑L0) (hB : E n B ≤ ↑L0) :
    E n (gap A B x 2) ≤ ↑(2*(2*L0)*n^2 : Nat)*E n (A++[x]) / n := by
  have h : 0 < (n:ℚ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  have hy := E_nonneg n (A++[x])
  apply (WordEval.separated hn ha hne hb (by decide) (by decide) hc).trans
  rw [if_pos rfl]
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hy) h.le
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((WordEval.fert_le n hne).trans hB) (by positivity : (0:ℚ) ≤ 1+n)) hy
  apply (add_le_add h1 h2).trans
  have hk : (1:ℚ) + (1+n)*n ≤ 2*2*(n:ℚ)^2 := by nlinarith
  have hl := mul_le_mul_of_nonneg_right hk (mul_nonneg (Nat.cast_nonneg L0) hy)
  push_cast
  field_simp
  linarith


end WordEvalGap
#print axioms WordEvalGap.full
#print axioms WordEvalGap.passive
#print axioms WordEvalGap.active
