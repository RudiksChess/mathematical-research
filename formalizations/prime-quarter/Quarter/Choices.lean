import Quarter.Envelope
import Quarter.Family

noncomputable section
namespace Quarter
open Filter Real Finset Lower

/-- For the leading constant, discard the small primes and use the
whole remaining initial segment. A dyadic PNT is unnecessary. -/
theorem choices : ∀ᶠ t : ℝ in atTop, ∃ B : Finset ℕ,
    exp (t/2) ≤ (B.card : ℝ) ∧ ∀ q ∈ B,
    q.Prime ∧ 10*t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 80*t*exp (t/2) := by
  filter_upwards [eventually_ge_atTop (32:ℝ),
    log_small.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with t ht hs
  have tp : 0 < t := by linarith
  have hl : log (16*t) ≤ t/2 := by
    rw [log_mul (by norm_num) tp.ne']
    linarith [(div_lt_iff₀ tp).mp hs,log_le_log (by norm_num : (0:ℝ)<16)
      (show 16 ≤ t by linarith)]
  let E := exp (t/2)
  have he : 16*t ≤ E := (log_le_iff_le_exp (by positivity : 0 < 16*t)).mp hl
  let u := 8*t*E
  have hu : 10 ≤ u := by unfold u; nlinarith
  have hlog : log u ≤ t := by
    unfold u E
    rw [log_mul (by positivity) (by positivity),log_exp]
    linarith [log_le_log (by positivity : 0 < 8*t) (show 8*t ≤ 16*t by linarith)]
  have hu' : 0 < log u := log_pos (by linarith)
  let N := ⌈4*u⌉₊ * 2 + 1
  have hn : 4*E ≤ (N.primesBelow.card : ℝ) + 1 := by
    calc
      _ ≤ u / (2 * log u) := by
        rw [le_div_iff₀ (by positivity)]
        unfold u
        change 4 * E * (2 * log (8*t*E)) ≤ _
        nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ E by linarith)]
      _ ≤ (trial u : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      _ ≤ _ := by
        rw [Nat.primesBelow_card_eq_primeCounting']
        exact add_le_add (Nat.cast_le.mpr (prime_count hu)) le_rfl
  let B := N.primesBelow \ range ⌈10*t⌉₊
  refine ⟨B,?_,?_⟩
  · have hcard : N.primesBelow.card ≤ B.card + ⌈10*t⌉₊ := by
      simpa [B] using card_le_card_sdiff_add_card (s:=N.primesBelow) (t:=range ⌈10*t⌉₊)
    have hc : (N.primesBelow.card : ℝ) ≤ B.card + (⌈10*t⌉₊:ℝ) := by exact_mod_cast hcard
    change E ≤ _
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 10*t by positivity)]
  intro q hq
  obtain ⟨hq,hnq⟩ := mem_sdiff.mp hq
  obtain ⟨hqn,hpr⟩ := Nat.mem_primesBelow.mp hq
  refine ⟨hpr,(Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp (mt mem_range.mpr hnq))),?_⟩
  have hnq' : (q:ℝ) ≤ (⌈4*u⌉₊:ℝ)*2 := by
    exact_mod_cast (show q ≤ ⌈4*u⌉₊*2 by unfold N at hqn; omega)
  have : (q:ℝ) ≤ 10*u := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*u by linarith)]
  exact this.trans_eq (by unfold u E; ring)

theorem choices_fit {t A r p : ℝ} (ht : 32 ≤ t) (ha : 0 < A) (hr : 0 < r)
    (hr' : r ≤ t) (hA : A ≤ √(exp t) / t^4) (hp : exp t < p) :
    80*t*exp (t/2) ≤ 2*(p / (8*A*r)) := by
  have tp : 0 < t := by linarith
  have he : exp (t/2)*exp (t/2) = exp t := by rw [← exp_add,add_halves]
  rw [← he, Real.sqrt_mul_self (exp_pos _).le] at hA
  have hc : 320*t^2 ≤ t^4 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 320 ≤ t^2 by nlinarith) (sq_nonneg t)]
  have h₁ : 320*t*A*r ≤ exp (t/2) := by
    calc
      _ ≤ 320*t*A*t := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = A * (320*t^2) := by ring
      _ ≤ A * t^4 := mul_le_mul_of_nonneg_left hc ha.le
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hA
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (exp_pos (t/2)).le]

end Quarter
