import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform prime placement from the explicit short interval theorem

The first route uses the **conclusion under GRH**
of Dudek, Grenié and Molteni, *Explicit short intervals for primes in
arithmetic progressions on GRH*, arXiv:1606.08616v2, Theorem 1.2,
second assertion (p. 2).  The input is restricted to positive centers
and radii.  The second route needs only a single prime, via a uniform interval theorem.
Each route states its analytic input as an explicit hypothesis.
-/

namespace Quarter.Placement
open Real Filter

/-- The many-primes assertion. Both size tests use the constants from the
paper, including the square on the right of the second inequality. -/
def DGM : Prop :=
  ∀ (q a : ℕ) (x h : ℝ), 3 ≤ q → a.Coprime q → 0 < x → 0 < h →
    (q.totient : ℝ) * (log ((q : ℝ)^2 * x^3) / 2 + 15) * √x ≤ h →
    (15 * (q.totient : ℝ) * log q * log (log q))^2 ≤ x →
    ∃ S : Finset ℕ, √x ≤ (S.card : ℝ) ∧
      ∀ p ∈ S, p.Prime ∧ p ≡ a [MOD q] ∧ |(p : ℝ) - x| < h

private theorem abs_log_log {a X : ℝ} (ha : 3 ≤ a) (haX : a ≤ X)
    (hL : 16 ≤ log X) : |log (log a)| ≤ log X := by
  have hpa : 0 < a := by linarith
  have hla : 1 / 2 ≤ log a := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hpa)
    rw [log_inv] at h
    have hi : a⁻¹ ≤ 1 / 2 := by
      rw [← one_div, div_le_div_iff₀ hpa (by norm_num)]
      linarith
    linarith
  have hp : 0 < log a := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h
    have hi : (log a)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ hp]
      linarith
    linarith
  · linarith only [log_le_sub_one_of_pos hp, log_le_log hpa haX]

private theorem size_test {A : ℕ} {X : ℝ} (hX : 1 ≤ X) (hL : 16 ≤ log X)
    (ha : 3 ≤ (A : ℝ)) (haX : (A : ℝ) ≤ X)
    (hcost : (A.totient : ℝ) * (log X)^4 ≤ √X) :
    (15 * (A.totient : ℝ) * log A * log (log A))^2 ≤ 3 * X / 2 := by
  have hA : 0 < (A : ℝ) := by linarith
  have hlog : 0 ≤ log A := log_nonneg (by linarith)
  have hpow : 15 * (log X)^2 ≤ (log X)^4 := by
    have hh : 15 ≤ (log X)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (log X))]
  have hlogX : 0 ≤ log X := by linarith
  have hbound : |15 * (A.totient : ℝ) * log A * log (log A)| ≤ √X := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 15 * (A.totient : ℝ) * log A by positivity)]
    calc
      _ ≤ 15 * (A.totient : ℝ) * log X * log X :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (log_le_log hA haX) (by positivity))
          (abs_log_log ha haX hL) (abs_nonneg _) (by positivity)
      _ ≤ (A.totient : ℝ) * (log X)^4 := by
        linarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) A.totient)]
      _ ≤ √X := hcost
  have hs := (le_sqrt (abs_nonneg _) (by linarith : 0 ≤ X)).mp hbound
  rw [sq_abs] at hs
  linarith only [hs, hX]

private theorem window_test {A : ℕ} {X : ℝ} (hX : 1 ≤ X) (hL : 16 ≤ log X)
    (ha : 3 ≤ (A : ℝ)) (haX : (A : ℝ) ≤ X)
    (hcost : (A.totient : ℝ) * (log X)^4 ≤ √X) :
    (A.totient : ℝ) * (log ((A : ℝ)^2 * (3*X/2)^3) / 2 + 15) * √(3*X/2) ≤ X/2 := by
  have hA : 0 < (A : ℝ) := by linarith
  have hx : 0 < X := by linarith
  have hxx : log (3*X/2) ≤ 2 * log X := by
    have h := log_le_log (by positivity : 0 < 3*X/2) (by linarith : 3*X/2 ≤ 2*X)
    rw [log_mul (by norm_num) hx.ne'] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), hL]
  have hfac : 4 * (log ((A : ℝ)^2 * (3*X/2)^3) / 2 + 15) ≤ (log X)^4 := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    norm_num
    have hsq : 16 * log X + 60 ≤ 2 * (log X)^2 := by nlinarith
    have h4 : 2 * (log X)^2 ≤ (log X)^4 := by
      have hh : 2 ≤ (log X)^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (log X))]
    linarith only [hxx, log_le_log hA haX, hsq, h4]
  have hb : (A.totient : ℝ) * (log ((A : ℝ)^2 * (3*X/2)^3) / 2 + 15) ≤ √X/4 := by
    linarith only [mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) A.totient), hcost]
  have hs : √(3*X/2) ≤ 2 * √X := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_sqrt hx.le, hx]
  calc
    _ ≤ √X/4 * (2 * √X) := mul_le_mul hb hs (sqrt_nonneg _) (by positivity)
    _ = X/2 := by nlinarith only [sq_sqrt hx.le]

/-- The progression lemma in the manuscript, with an explicit threshold.
The output interval is open at both ends. -/
theorem place (hdgm : DGM) {X : ℝ} (hX : 1 ≤ X) (hL : 16 ≤ log X)
    {A D : ℕ} (ha : 3 ≤ A) (hs : (A : ℝ) ≤ √X / (log X)^4) (hc : D.Coprime A) :
    ∃ S : Finset ℕ, √X ≤ (S.card : ℝ) ∧
      ∀ p ∈ S, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) < 2*X ∧ p ≡ D [MOD A] := by
  have hx : 0 < X := by linarith
  have hl : 1 ≤ log X := by linarith
  have ha' : 3 ≤ (A : ℝ) := by exact_mod_cast ha
  have ha1 : (A : ℝ) * (log X)^4 ≤ √X :=
    (le_div_iff₀ (pow_pos (by linarith : 0 < log X) _)).mp hs
  have haX : (A : ℝ) ≤ X := by
    calc
      _ ≤ (A : ℝ) * (log X)^4 := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hl)
      _ ≤ √X := ha1
      _ ≤ X := sqrt_le_iff.mpr ⟨hx.le, by nlinarith⟩
  have hcost : (A.totient : ℝ) * (log X)^4 ≤ √X :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le A))
      (by positivity : 0 ≤ (log X)^4)).trans ha1
  obtain ⟨S, hS, hp⟩ := hdgm A D (3*X/2) (X/2) ha hc (by positivity) (by positivity)
    (window_test hX hL ha' haX hcost) (size_test hX hL ha' haX hcost)
  refine ⟨S, (sqrt_le_sqrt (by linarith : X ≤ 3*X/2)).trans hS, ?_⟩
  intro p h
  obtain ⟨hprime, hmod, habs⟩ := hp p h
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  exact ⟨hprime, by linarith, by linarith, hmod⟩

theorem exists_prime (hdgm : DGM) {X : ℝ} (hX : 1 ≤ X) (hL : 16 ≤ log X)
    {A D : ℕ} (ha : 3 ≤ A) (hs : (A : ℝ) ≤ √X / (log X)^4) (hc : D.Coprime A) :
    ∃ p : ℕ, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) < 2*X ∧ p ≡ D [MOD A] := by
  obtain ⟨S, hS, hp⟩ := place hdgm hX hL ha hs hc
  have hpos : 0 < (S.card : ℝ) := (sqrt_pos.mpr (by linarith : 0 < X)).trans_le hS
  obtain ⟨p, h⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨p, hp p h⟩

theorem eventually_place (hdgm : DGM) :
    ∀ᶠ X : ℝ in atTop, ∀ A D : ℕ, 3 ≤ A → (A : ℝ) ≤ √X / (log X)^4 → D.Coprime A →
      ∃ S : Finset ℕ, √X ≤ (S.card : ℝ) ∧
        ∀ p ∈ S, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) < 2*X ∧ p ≡ D [MOD A] := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 16)] with X hX hL
  exact fun _ _ ↦ place hdgm hX hL

/-- A single prime for each sufficiently large scale suffices for the limsup. -/
def HasPrime : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ A D : ℕ, 3 ≤ A → (A : ℝ) ≤ √X / (log X)^4 → D.Coprime A →
    ∃ p : ℕ, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) < 2*X ∧ p ≡ D [MOD A]

theorem hasPrime_of_dgm (hdgm : DGM) : HasPrime := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 16)] with X hX hL
  exact fun _ _ ↦ exists_prime hdgm hX hL

/-- The proposition `CramerGaps.UniformShortIntervalSharp` from Touko Ursin's
`cramer-gaps` (commit f401decc, Uniform/Statements4.lean).  Its proof under
GRH is external to this project. -/
def UniformShortIntervalSharp : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (a : ℕ), a.Coprime q → ∀ y : ℝ, 2 ≤ y →
    K * q.totient * log y ≤ √y →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ y < p ∧
      (p : ℝ) ≤ y + K * q.totient * √y * log y

/-- A second route to the same limsup input, using only a uniform bound
on gaps in a residue class. -/
theorem hasPrime_of_uniform (hu : UniformShortIntervalSharp) : HasPrime := by
  obtain ⟨K, hK, h⟩ := hu
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop (K+2))] with X hX hL
  intro A D ha hs hc
  haveI : NeZero A := ⟨by omega⟩
  have hx : 0 < X := by linarith
  have hl : 1 ≤ log X := by linarith
  have hl' : 0 < log X := by linarith
  have hcost : K * (A.totient : ℝ) * log X < √X := by
    calc
      _ ≤ K * (A : ℝ) * log X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le A)) hK.le) hl'.le
      _ < log X * (A : ℝ) * log X :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith)
          (by exact_mod_cast (show 0 < A by omega))) hl'
      _ = (A : ℝ) * (log X)^2 := by ring
      _ ≤ (A : ℝ) * (log X)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (Nat.cast_nonneg _)
      _ ≤ √X := (le_div_iff₀ (by positivity : 0 < (log X)^4)).mp hs
  obtain ⟨p, hp, hm, hlo, hhi⟩ := h A D hc X hX hcost.le
  refine ⟨p, hp, hlo, ?_, hm⟩
  have hw := mul_lt_mul_of_pos_right hcost (sqrt_pos.mpr hx)
  rw [mul_self_sqrt hx.le] at hw
  linarith only [hw, hhi]

end Quarter.Placement
