import Quarter.Envelope
import Quarter.Lower

/-! For the leading term, choose labels up to 10t and reserve six
factors of 10t in the product budget. This avoids any asymptotic
formula for the primorial. -/
open Real Filter Topology Finset
namespace Quarter

private theorem modulus_bound {t : ℝ} (ht : 10 ≤ t)
    {r : ℕ} (hr : (r : ℝ) + 6 ≤ t / (2 * log (10*t)))
    (a : Fin r → ℕ) (ha : ∀ i, (a i : ℝ) ≤ 10*t) :
    (Lower.modulus a : ℝ) ≤ sqrt (exp t) / t^6 := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < log (10*t) := log_pos (by linarith)
  have hb : (r + 6 : ℝ) * log (10*t) ≤ t / 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * log (10*t))).mp hr]
  have he := exp_le_exp.mpr hb
  rw [← Nat.cast_ofNat (n := 6),← Nat.cast_add, exp_nat_mul,exp_log (by positivity),
    exp_half,pow_add] at he
  apply (le_div_iff₀ (by positivity : 0 < t^6)).mpr
  refine le_trans ?_ he
  apply mul_le_mul _ (pow_le_pow_left₀ ht0.le (show t ≤ 10*t by linarith) 6)
    (by positivity) (by positivity)
  unfold Lower.modulus
  rw [Nat.cast_prod]
  simpa using prod_le_prod (s := univ) (fun i _ => Nat.cast_nonneg (a i))
    (fun i _ => ha i)

/-- Approaching the optimizing scale with enough room for the arithmetic
progression estimate. The index of 11 is 4, starting at index 0 for 2. -/
theorem labels : ∀ᶠ t : ℝ in atTop,
    let r := ⌊t / (2 * log (10*t))⌋₊ - 6
    0 < r ∧ (r : ℝ) ≤ t ∧
    ∃ a : Fin r → ℕ, Function.Injective a ∧
      (∀ i, (a i).Prime ∧ 11 ≤ a i ∧ (a i : ℝ) ≤ 10*t) ∧
      3 ≤ Lower.modulus a ∧ (Lower.modulus a : ℝ) ≤ sqrt (exp t) / t^6 := by
  filter_upwards [eventually_ge_atTop (10:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    log_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/28))] with t ht hl hs
  let b := ⌊t / (2 * log (10*t))⌋₊
  let r := b - 6
  have ht0 : 0 < t := by linarith
  have hd : log t ≤ log (10*t) := log_le_log ht0 (by linarith)
  have hd' : log (10*t) ≤ 2 * log t := by
    rw [log_mul (by norm_num) ht0.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ) < 10) ht]
  have hden : 0 < 2 * log (10*t) := by linarith
  have hb : 7 ≤ b := by
    apply Nat.le_floor
    rw [le_div_iff₀ hden]
    norm_num
    linarith only [(div_lt_iff₀ ht0).mp hs,hd']
  have he : r + 6 = b := by omega
  have hr : 0 < r := by omega
  have hfl : (r : ℝ) + 6 ≤ t / (2 * log (10*t)) := by
    rw [← Nat.cast_ofNat (n:=6), ← Nat.cast_add, he]
    exact Nat.floor_le (by positivity)
  have hbt : (r : ℝ) ≤ t := by
    have := div_le_self ht0.le (show 1 ≤ 2 * log (10*t) by linarith)
    linarith
  have hbc : b ≤ trial t := Nat.floor_mono
    (div_le_div_of_nonneg_left ht0.le (by linarith) (by linarith))
  let a : Fin r → ℕ := fun i => Nat.nth Nat.Prime (i.val + 4)
  have ha (i : Fin r) : (a i).Prime ∧ 11 ≤ a i ∧ (a i : ℝ) ≤ 10*t := by
    refine ⟨Nat.prime_nth_prime _,?_,?_⟩
    · apply (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).mp
      rw [show Nat.count Nat.Prime 11 = 4 by decide]
      omega
    · have hm := hbc.trans (prime_count ht)
      have hj : i.val + 4 < (⌈4*t⌉₊*2+1).primeCounting' := by omega
      have hq : a i < ⌈4*t⌉₊*2+1 := Nat.nth_lt_of_lt_count hj
      have hc : (a i : ℝ) ≤ (⌈4*t⌉₊:ℝ)*2 := by
        exact_mod_cast (show a i ≤ ⌈4*t⌉₊*2 by omega)
      linarith only [hc,ht, Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*t)]
  refine ⟨hr,hbt,a,?_,ha,?_,modulus_bound ht hfl a (fun i => (ha i).2.2)⟩
  · intro i j e
    exact Fin.ext (Nat.add_right_cancel (Nat.nth_injective Nat.infinite_setOf_prime e))
  · let i : Fin r := ⟨0,hr⟩
    exact (show 3 ≤ a i from le_trans (by decide) (ha i).2.1).trans
      (single_le_prod' (f:=a) (fun j _ => (ha j).1.pos) (mem_univ i))

end Quarter
