import Mathlib

/-!
# Uniform placement from a fourth-power logarithmic error

The hypothesis is the type of `ErdosGRH.psi_AP_four_unconditional` from
Rahil Banthia's `grh-bridge-lean` at ab0e8163. We difference its estimates
at X and 3X/2. Proper prime powers in the interval cost at most the global
Chebyshev bound at 3X/2. Two additional logarithms in the modulus cutoff
absorb the unspecified constant uniformly over all residue classes.
-/

namespace Quarter
open Filter Real
noncomputable section

def PsiBound : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
        - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4

private def mass {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

private theorem prime_interval {q D : ℕ} [NeZero q] {X Y : ℝ}
    (hx : 2 ≤ X) (hxy : X ≤ Y)
    (h : mass (D : ZMod q) X + 2 * √Y * log Y < mass (D : ZMod q) Y) :
    ∃ p : ℕ, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ Y ∧ p ≡ D [MOD q] := by
  by_contra missing
  have hle : mass (D : ZMod q) Y ≤
      mass (D : ZMod q) X + (Chebyshev.psi Y - Chebyshev.theta Y) := by
    let f := ArithmeticFunction.vonMangoldt.residueClass (D : ZMod q)
    have split : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n) =
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, if n ≤ ⌊X⌋₊ then f n else 0 := by
      rw [← Finset.sum_filter]
      have le := Nat.floor_mono hxy
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    unfold mass
    rw [split, Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter,
      show Finset.Ioc 0 ⌊Y⌋₊ = Finset.Icc 1 ⌊Y⌋₊ from rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases hnx : n ≤ ⌊X⌋₊
    · rw [ite_eq_left hnx]
      exact le_add_of_nonneg_right (by split <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
    rw [ite_eq_right hnx,zero_add]
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq]
    by_cases hc : (n : ZMod q) = (D : ZMod q)
    · by_cases hp : n.Prime
      · have lower : X < (n : ℝ) := lt_of_not_ge fun he =>
          hnx ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr he)
        have upper := (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp (Finset.mem_Icc.mp hn).2
        exact (missing ⟨n,hp,lower,upper,(ZMod.natCast_eq_natCast_iff _ _ _).mp hc⟩).elim
      · simp [hc,hp]
    · by_cases hp : n.Prime <;> simp [hc,hp,ArithmeticFunction.vonMangoldt_nonneg]
  have ht := Chebyshev.psi_sub_theta_le (by linarith : 1 ≤ Y)
  linarith only [ht,hle,h]

private theorem error_bounds {C B A X y : ℝ} (hC : C ≤ B) (hB : 1 ≤ B)
    (hx : 2 ≤ X) (hL : 1 ≤ log X) (ha : 1 ≤ A) (hax : A ≤ X)
    (hl : X ≤ y) (hu : y ≤ 2*X) :
    C * √y * log (A*y)^4 ≤ 162 * (B * √X * (log X)^4) ∧
    2 * √y * log y ≤ 8 * (B * √X * (log X)^4) := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y := by linarith
  have hb0 : 0 ≤ B := by linarith
  have hL0 : 0 ≤ log X := by linarith
  have hs : √y ≤ 2 * √X := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [sq_sqrt hx0.le, hu, hx0]⟩
  have hlog : log y ≤ 2 * log X := by
    have e := log_le_log hy0 hu
    rw [log_mul (by norm_num) hx0.ne'] at e
    linarith only [e,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hprod : log (A*y) ≤ 3 * log X := by
    have ha0 : 0 < A := by linarith
    rw [log_mul ha0.ne' hy0.ne']
    linarith only [log_le_log ha0 hax,hlog]
  have hp0 : 0 ≤ log (A*y) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le ha (by linarith))
  constructor
  · calc
      _ ≤ B * (2 * √X) * (3 * log X)^4 :=
        mul_le_mul (mul_le_mul hC hs (sqrt_nonneg _) hb0)
          (pow_le_pow_left₀ hp0 hprod 4) (by positivity) (by positivity)
      _ = _ := by ring
  · have h4 : log X ≤ (log X)^4 := by
      simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 4)
    calc
      _ ≤ 2 * (2 * √X) * (2 * (log X)^4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
          (hlog.trans (mul_le_mul_of_nonneg_left h4 (by norm_num)))
          (log_nonneg (by linarith)) (by positivity)
      _ = 8 * (1 * √X * (log X)^4) := by ring
      _ ≤ _ := by gcongr

private theorem main_term {B X φ : ℝ} (hb : 1 ≤ B) (hx : 2 ≤ X)
    (hL : 700 * B ≤ log X) (hφ : 0 < φ) (hs : φ ≤ √X / (log X)^6) :
    X / φ + 332 * (B * √X * (log X)^4) < (3*X/2) / φ := by
  have hl : 0 < log X := by linarith
  have hp : 0 < √X := sqrt_pos.mpr (by linarith)
  have hscale : √X * (log X)^6 ≤ X / φ := by
    rw [le_div_iff₀ hφ]
    have h := (le_div_iff₀ (by positivity : 0 < (log X)^6)).mp hs
    calc
      _ = √X * (φ * (log X)^6) := by ring
      _ ≤ √X * √X := mul_le_mul_of_nonneg_left h hp.le
      _ = X := mul_self_sqrt (by linarith)
  have hh : 664 * B < (log X)^2 := by nlinarith
  have hlt : 664 * (B * √X * (log X)^4) < √X * (log X)^6 := by
    linarith only [mul_lt_mul_of_pos_right hh (show 0 < √X * (log X)^4 by positivity)]
  rw [show (3*X/2) / φ = 3/2 * (X / φ) by ring]
  linarith only [hlt,hscale]

theorem prime_supply (psi : PsiBound) :
    ∀ᶠ X : ℝ in atTop, ∀ A D : ℕ, 3 ≤ A → (A : ℝ) ≤ √X / (log X)^6 → D.Coprime A →
      ∃ p : ℕ, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) < 2*X ∧ p ≡ D [MOD A] := by
  obtain ⟨C,hC⟩ := psi
  let B := max C 1
  have hb : 1 ≤ B := le_max_right _ _
  have hcb : C ≤ B := le_max_left _ _
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop (700*B))] with X hx hL
  intro A D ha hs hc
  have : NeZero A := ⟨by omega⟩
  have hlog : 1 ≤ log X := by linarith
  have ha1 : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have hax : (A : ℝ) ≤ X := by
    calc
      _ ≤ (A : ℝ) * (log X)^6 := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hlog)
      _ ≤ √X := (le_div_iff₀ (by positivity : 0 < (log X)^6)).mp hs
      _ ≤ X := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hu : IsUnit (D : ZMod A) := (ZMod.isUnit_iff_coprime D A).mpr hc
  have hy : X ≤ 3*X/2 := by linarith
  have hφ : 0 < (A.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hm := main_term hb hx hL hφ ((Nat.cast_le.mpr (Nat.totient_le A)).trans hs)
  have e := (error_bounds hcb hb hx hlog ha1 hax le_rfl (by linarith)).1
  obtain ⟨f,g⟩ := error_bounds hcb hb hx hlog ha1 hax hy (by linarith)
  have ex := (abs_le.mp ((hC A _ hu X hx).trans e)).2
  have ey := (abs_le.mp ((hC A _ hu _ (hx.trans hy)).trans f)).1
  have hgap : mass (D : ZMod A) X + 2 * √(3*X/2) * log (3*X/2) <
      mass (D : ZMod A) (3*X/2) := by
    unfold mass
    linarith only [hm,g,ex,ey]
  obtain ⟨p,hp,lo,hi,hd⟩ := prime_interval hx hy hgap
  exact ⟨p,hp,lo,by linarith,hd⟩

end
end Quarter
