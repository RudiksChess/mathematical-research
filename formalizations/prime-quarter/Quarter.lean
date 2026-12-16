import Quarter.Main
import Quarter.Finite

/-! The two real-valued limsups refer to the counts of distinct input words. -/
namespace Quarter
open Filter

theorem upper_limsups :
    limsup (ratio height) primes ≤ 1/4 ∧ limsup (ratio width) primes ≤ 1/4 := by
  have hu (f : ℕ → ℕ) (h : ∀ a : ℝ, 1/4 < a → ∀ᶠ p in primes, ratio f p ≤ a) :
      limsup (ratio f) primes ≤ 1/4 := by
    have lo : ∀ᶠ p in primes, 0 ≤ ratio f p := by
      filter_upwards [prime_logs.eventually (eventually_gt_atTop 1)] with p hp
      exact div_nonneg (Real.log_natCast_nonneg _) (scale_pos hp).le
    exact (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le primes lo)
      (isBoundedUnder_of_eventually_le (h 1 (by norm_num)))).mpr h
  exact ⟨hu height (fun a ha => (prime_upper a ha).mono fun _ h => h.2.1),
    hu width (fun a ha => (prime_upper a ha).mono fun _ h => h.2.2)⟩

theorem both_limsups (ap : Placement.HasPrime) :
    limsup (ratio height) primes = 1/4 ∧ limsup (ratio width) primes = 1/4 :=
  sharp ap

end Quarter
