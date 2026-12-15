import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Real Filter Topology
open Finset
noncomputable section
namespace Quarter

/-- The first j primes, indexed from zero. -/
def S (j : ℕ) := ∑ i ∈ range j, log (Nat.nth Nat.Prime i : ℝ)
def objective (t : ℝ) (j : ℕ) := (j : ℝ) * (t - S j)
def trial (t : ℝ) := ⌊t / (2 * log t)⌋₊
def scale (t : ℝ) := t ^ 2 / log t

theorem log_small : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero

theorem deficit (j : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    (j : ℝ) * log y ≤ S j + (y+1) * log y := by
  have h : ∀ i : ℕ, log y ≤ log (Nat.nth Nat.Prime i : ℝ) +
      (if i < ⌈y⌉₊ then log y else 0) := by
    intro i
    split
    · have hp := (Nat.prime_nth_prime i).one_lt
      exact le_add_of_nonneg_left (log_nonneg (by exact_mod_cast hp.le))
    · rw [add_zero]
      apply log_le_log (by linarith)
      apply (Nat.le_ceil y).trans
      exact_mod_cast (show ⌈y⌉₊ ≤ i by omega).trans
        (Nat.le_nth (fun hf => (Nat.infinite_setOf_prime hf).elim))
  have hh := sum_le_sum (s:=range j) (fun i _ => h i)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
    nsmul_eq_mul,nsmul_eq_mul] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (log_nonneg hy)))
  have hc := card_le_card (show (range j).filter (· < ⌈y⌉₊) ⊆ range ⌈y⌉₊ from
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
  rw [card_range] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ y)).le

/-- Elementary lower bound on the number of primes. -/
theorem binom (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ) * log 4 < ((n*2+1).primeCounting' + 1 : ℝ) * log (2 * (n:ℝ)) := by
  have hl : n.centralBinom ≤ (2*n)^((2*n+1).primeCounting') := by
    rw [← Nat.prod_pow_factorization_centralBinom, ← Nat.primesBelow_card_eq_primeCounting']
    let f := fun p : ℕ => p ^ n.centralBinom.factorization p
    have eq : (∏ p ∈ range (2*n+1), f p) = ∏ p ∈ (2*n+1).primesBelow, f p := by
      symm
      apply prod_subset
      · exact fun p hp => mem_range.mpr (Nat.mem_primesBelow.mp hp).1
      intro p hp h
      have np : ¬p.Prime := fun e => h (Nat.mem_primesBelow.mpr ⟨mem_range.mp hp,e⟩)
      simp [f,Nat.factorization_eq_zero_of_not_prime _ np]
    refine eq.le.trans ?_
    rw [← prod_const]
    exact prod_le_prod' (fun _ _ => Nat.pow_factorization_choose_le (by omega))
  have h : 4^n < (2*n)^((2*n+1).primeCounting'+1) := by
    rw [pow_succ',mul_comm (2*n) _] -- use the extra factor to absorb n
    exact (Nat.four_pow_lt_mul_centralBinom _ hn).trans_le
      ((Nat.mul_le_mul (by omega : n ≤ 2*n) hl).trans_eq (mul_comm _ _))
  have h' := log_lt_log (by positivity : (0:ℝ) < 4^n)
    (show (4:ℝ)^n < (2*(n:ℝ))^((2*n+1).primeCounting'+1) by exact_mod_cast h)
  rw [log_pow, log_pow, Nat.cast_add, Nat.cast_one] at h'
  rwa [mul_comm n 2]

theorem prime_count {t : ℝ} (ht : 10 ≤ t) :
    trial t ≤ (⌈4*t⌉₊*2+1).primeCounting' := by
  let n := ⌈4*t⌉₊
  have h₁ : 4*t ≤ n := Nat.le_ceil _
  have h₂ : (n:ℝ) < 4*t+1 := Nat.ceil_lt_add_one (by linarith)
  have hn : 4 ≤ n := by exact_mod_cast (show (4:ℝ) ≤ n by linarith)
  have ht' : 0 < log t := log_pos (by linarith)
  have ht0 : 0 < t := by linarith
  have h₄ : 3/4 ≤ log 4 := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4⁻¹)
    rw [log_inv] at this
    linarith
  have hc : trial t ≤ (n*2+1).primeCounting' := by
    by_contra! h
    have ha : ((n*2+1).primeCounting' + 1 : ℝ) ≤ t / (2*log t) :=
      (show ((n*2+1).primeCounting' + 1 : ℝ) ≤ trial t by exact_mod_cast h).trans
        (Nat.floor_le (by positivity))
    have hb : log (2 * (n:ℝ)) ≤ 2 * log t := by
      have := log_le_log (by positivity : 0 < 2 * (n:ℝ))
        (show 2*(n:ℝ) ≤ t^2 by nlinarith)
      simpa [log_pow] using this
    have he := (binom n hn).trans_le (mul_le_mul_of_nonneg_left hb (by positivity))
    have hf := (le_div_iff₀ (by positivity : 0 < 2 * log t)).mp ha
    nlinarith
  exact hc

theorem label_bound {t : ℝ} (ht : 10 ≤ t) :
    S (trial t) ≤ (trial t : ℝ) * log (10*t) := by
  let n := ⌈4*t⌉₊
  have h₁ : 4*t ≤ n := Nat.le_ceil _
  have h₂ : (n:ℝ) < 4*t+1 := Nat.ceil_lt_add_one (by linarith)
  have hc : trial t ≤ (n*2+1).primeCounting' := prime_count ht
  unfold S
  conv_rhs => rw [← card_range (trial t), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  have hq := Nat.nth_lt_of_lt_count (p:=Nat.Prime) (n:=n*2+1)
    ((mem_range.mp hi).trans_le hc)
  have hp := (Nat.prime_nth_prime i).pos
  apply log_le_log (by positivity)
  have : (Nat.nth Nat.Prime i : ℝ) ≤ n*2 := by
    exact_mod_cast (show Nat.nth Nat.Prime i ≤ n*2 by omega)
  linarith

/-- Explicit bounds for the normalized envelope, with no asymptotic input
about the distribution of primes. -/
def cap (t : ℝ) :=
  (1 + 1 / log t + log t / t)^2 / (4 * (1 - 2 * (log (log t) / log t)))
def base (t : ℝ) :=
  (1/2 - log t / t) * (1/2 - log 10 / log t / 2)

theorem cap_limit : Tendsto cap atTop (𝓝 (1/4)) := by
  have a := ((tendsto_const_nhds (x:=(1:ℝ))).add
    (tendsto_log_atTop.const_div_atTop 1)).add log_small
  have b := (tendsto_const_nhds (x:=(4:ℝ))).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((log_small.comp tendsto_log_atTop).const_mul 2))
  unfold cap; simpa [Function.comp_def,Pi.div_def] using (a.pow 2).div b (by norm_num)

theorem base_limit : Tendsto base atTop (𝓝 (1/4)) := by
  have h := ((tendsto_const_nhds (x:=(1/2:ℝ))).sub log_small).mul
    ((tendsto_const_nhds (x:=(1/2:ℝ))).sub
      ((tendsto_log_atTop.const_div_atTop (log 10)).div_const 2))
  norm_num at h
  exact h

theorem scale_pos {t : ℝ} (h : 1 < t) : 0 < scale t :=
  div_pos (sq_pos_of_pos (by linarith)) (log_pos h)

theorem trial_lower {t : ℝ} (ht : 10 ≤ t) :
    base t ≤ objective t (trial t) / scale t := by
  have h : 0 < t := by linarith
  have l := log_pos (show 1 < t by linarith)
  have h₁ : 0 ≤ t - t / (2 * log t) * log (10*t) := by
    rw [log_mul (by norm_num) h.ne', div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (log_le_log (by norm_num) ht) h.le]
  have h₂ : (trial t : ℝ) ≤ t / (2 * log t) := Nat.floor_le (by positivity)
  have hl := (label_bound ht).trans (mul_le_mul_of_nonneg_right h₂
    (log_nonneg (by linarith)))
  have hf : t / (2 * log t) - 1 ≤ (trial t : ℝ) := by
    unfold trial
    linarith [Nat.lt_floor_add_one (t / (2 * log t))]
  have hm := mul_le_mul hf (sub_le_sub_left hl t) h₁ (by positivity)
  apply le_trans _ (div_le_div_of_nonneg_right hm (scale_pos (by linarith)).le)
  unfold base scale
  rw [log_mul (by norm_num) h.ne']
  exact le_of_eq (by field_simp; ring)

theorem score_upper : ∀ᶠ t : ℝ in atTop, ∀ j, objective t j / scale t ≤ cap t := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    (log_small.comp tendsto_log_atTop).eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    eventually_gt_atTop 1] with t hl he ht j
  change log (log t) / log t < 1/2 at he
  have h : 0 < t := by linarith
  have l : 0 < log t := by linarith
  let y := t / log t ^ 2
  have hy : 0 < y := by unfold y; positivity
  have eq : log y = log t - 2 * log (log t) := by
    simp [y, log_div h.ne' (pow_ne_zero 2 l.ne'), log_pow]
  have lp : 0 < log y := by
    rw [eq]
    linarith [(div_lt_iff₀ l).mp he]
  have ly : log y ≤ log t := by linarith [log_nonneg hl.le]
  have d := (deficit j ((log_pos_iff hy.le).mp lp).le).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ly (by positivity)))
  let u := t + (y+1)*log t
  have hs : objective t j ≤ u^2 / (4*log y) := by
    have h₁ : objective t j ≤ j * (u - j*log y) :=
      mul_le_mul_of_nonneg_left (by unfold u; linarith) (by positivity)
    apply h₁.trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u - 2 * j * log y)]
  apply le_trans (div_le_div_of_nonneg_right hs (scale_pos ht).le)
  have hu : u = t * (1 + 1 / log t + log t / t) := by
    unfold u y
    field_simp
    ring
  have heq : 1 - 2 * (log (log t) / log t) = log y / log t := by
    rw [eq]
    field_simp
  unfold scale cap
  rw [hu, heq]
  exact le_of_eq (by field_simp)

end Quarter
