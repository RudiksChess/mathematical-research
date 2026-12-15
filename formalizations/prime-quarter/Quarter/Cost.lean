import Quarter.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Leading constant via a single integer cutoff
The stopped values need not be factored. A divisor at least two uses
up the same order budget whether or not it is prime. Counting the small
values themselves loses a logarithm in the remainder, which vanishes
on the scale of the leading term.
-/

open Real Filter Topology
noncomputable section
namespace Quarter.Upper.Tree

private theorem log_cutoff {N : ℕ} (hN : 1 ≤ N) (m : Mode) (c : Tree)
    (hp : ((spare m c).series 0).Prime) :
    (mass m c : ℝ) * log N ≤ log c.weight +
      ((N : ℝ)*(2*((spare m c).spares : ℝ))+2*(N : ℝ)^2) * log N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hP : 0 < (c.weight : ℝ) := by exact_mod_cast c.weight_pos
  have h := log_le_log (by positivity : 0 < (N : ℝ)^(mass m c))
    (show (N : ℝ)^(mass m c) ≤ (c.weight : ℝ) *
      (N : ℝ)^(N*(2*(spare m c).spares)+2*N^2) by exact_mod_cast cutoff m c hN hp)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  push_cast at h
  exact h

private theorem mass_bound (m : Mode) (c : Tree) {s : ℕ} {t r : ℝ} (ht : 2 ≤ t)
    (hr : 1/3 ≤ r) (hr' : r < 1/2)
    (hp : ((spare m c).series 0).Prime)
    (hc : (spare m c).Truncated ((spare m c).series 0) s)
    (hs : (s : ℝ) ≤ t^(1/6 : ℝ)) :
    (mass m c : ℝ) * r * log t ≤ log c.weight + 32 * t^(2*r) * log t := by
  have t₁ : 1 ≤ t := by linarith
  have t₀ : 0 < t := by linarith
  have r₀ : 0 ≤ r := by linarith
  have h₁ := Real.one_le_rpow t₁ r₀
  let N := ⌈t^r⌉₊
  have hN : t^r ≤ (N : ℝ) := Nat.le_ceil _
  have hN' : (N : ℝ) ≤ 2*t^r := by
    have h : (N : ℝ) < t^r + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hN₁ : 1 ≤ (N : ℝ) := h₁.trans hN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hlo : r*log t ≤ log N := by
    simpa only [log_rpow t₀] using log_le_log (by positivity) hN
  have hhi : log N ≤ 2*log t := by
    apply (log_le_log hN₀ hN').trans
    rw [log_mul (by norm_num) (by positivity), log_rpow t₀]
    nlinarith [log_le_log (by norm_num) ht,log_nonneg t₁]
  have hb : ((spare m c).spares : ℝ) ≤ 2*t^r := by
    have ha : ((spare m c).spares : ℝ) ≤ ((s:ℝ)+1)*s := by
      exact_mod_cast spare_count _ hp.one_lt hc
    have hu := Real.one_le_rpow t₁ (show 0 ≤ (1/6:ℝ) by norm_num)
    apply ha.trans
    apply (mul_le_mul (show (s:ℝ)+1 ≤ 2*t^(1/6:ℝ) by linarith) hs
      (by positivity) (by positivity)).trans
    rw [mul_assoc, ← Real.rpow_add t₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t₁
      (by linarith)) (by norm_num)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (mass m c:ℝ))).trans
  have h := log_cutoff (show 1 ≤ N by exact_mod_cast hN₁) m c hp
  apply h.trans
  apply add_le_add le_rfl
  have h₃ : (N : ℝ)*(2*((spare m c).spares : ℝ))+2*(N : ℝ)^2 ≤
      16 * t^(2*r) := by
    have hi := mul_le_mul hN' (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)
    rw [two_mul r, Real.rpow_add t₀]
    nlinarith [pow_le_pow_left₀ hN₀.le hN' 2]
  apply (mul_le_mul h₃ hhi (log_nonneg hN₁) (by positivity)).trans
  exact le_of_eq (by ring)

private theorem normalise {t r C L W M : ℝ} (ht : 2 ≤ t) (hr : 1/3 ≤ r)
    (hW : 0 ≤ W) (hw : W ≤ t)
    (hM : M * r * log t ≤ W + 32 * t^(2*r) * log t)
    (hL : L ≤ M/2 * (t-W) + C * t^(11/6:ℝ)) :
    2*r * (L / (t^2 / log t)) ≤ 1/4 + 32 * (log t / t^(1-2*r)) +
      (2*r*C) * (log t / t^(1/6:ℝ)) := by
  have t₀ : 0 < t := by linarith
  have l := log_pos (show 1 < t by linarith)
  have h : 2*r*L*log t ≤
      t^2/4 + 32*t^(2*r)*log t*t + 2*r*C*t^(11/6:ℝ)*log t := by
    have he := mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hw)
    have hE := mul_le_mul_of_nonneg_left (show t-W ≤ t by linarith)
      (show 0 ≤ 32*t^(2*r)*log t by positivity)
    have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*r*log t by
      have : 0 < r := by linarith
      positivity)
    linarith only [he,hE,hh,sq_nonneg (t/2-W)]
  calc
    _ = 2*r*L*log t / t^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (sq_nonneg t)
    _ = _ := by
      have h₁ : t^(1-2*r) = t / t^(2*r) := by
        rw [Real.rpow_sub t₀, Real.rpow_one]
      have h₂ : t^(11/6:ℝ) = t^2 / t^(1/6:ℝ) := by
        rw [show (11/6:ℝ) = 2 - 1/6 by norm_num, Real.rpow_sub t₀, Real.rpow_two]
      rw [h₁, h₂]
      field_simp

private theorem eventual_error (C a r : ℝ) (hr : r < 1/2) (ha : 1/4 < 2*r*a) :
    ∀ᶠ t : ℝ in atTop, 1/4 + 32 * (log t / t^(1-2*r)) +
      (2*r*C) * (log t / t^(1/6:ℝ)) ≤ 2*r*a := by
  have he := (isLittleO_log_rpow_atTop (r:=1-2*r) (by linarith)).tendsto_div_nhds_zero
  have hf := (isLittleO_log_rpow_atTop (r:=(1/6:ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have h := ((tendsto_const_nhds (x:=(1/4:ℝ))).add (he.const_mul 32)).add
    (hf.const_mul (2*r*C))
  simp only [mul_zero,add_zero] at h
  exact (h.eventually_lt_const ha).mono (fun _ ht => ht.le)

/-- Leading-order upper bound from a truncated coefficient tree and
the geometric estimate for the lift lengths. -/
theorem cost_limit (C a : ℝ) (ha : 1/4 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ (m : Mode) (c : Tree) (s : ℕ) (z : ℝ),
      ((spare m c).series 0).Prime →
      (spare m c).Truncated ((spare m c).series 0) s →
      (s : ℝ) ≤ t ^ (1 / 6 : ℝ) →
      log ((spare m c).series 0 : ℝ) = t →
      log z ≤ (mass m c : ℝ) / 2 * (t - log (c.weight : ℝ)) +
        C * t ^ (11 / 6 : ℝ) →
      log z / (t^2 / log t) ≤ a := by
  have a₀ : 0 < a := by linarith
  have lo : max (1/3:ℝ) (1/(8*a)) < 1/2 := by
    apply max_lt (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨r,hr,hr'⟩ := exists_between lo
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  rw [div_lt_iff₀ (by positivity)] at hr₂
  have ha' : 1/4 < 2*r*a := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ), eventual_error C a r hr' ha'] with
    t ht he m c s z hp hc hs heq hz
  have hw : log c.weight ≤ t := by
    rw [← heq]
    exact log_le_log (by exact_mod_cast c.weight_pos)
      (by exact_mod_cast c.weight_le.trans (strict m c).le)
  have hw₀ : 0 ≤ log c.weight := log_nonneg (by
    exact_mod_cast (show 1 ≤ c.weight from c.weight_pos))
  have h := normalise ht hr₁.le hw₀ hw (mass_bound m c ht hr₁.le hr' hp hc hs) hz
  exact le_of_mul_le_mul_left (h.trans he) (by linarith)

end Quarter.Upper.Tree
