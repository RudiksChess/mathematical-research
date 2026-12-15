import Std

/-! Finite combinatorics of the last dense suffix. A r counts active
positions among the last r. No analytic or interpolation lemmas assumed. -/
namespace Dense

def eligible (A : Nat → Nat) (q l : Nat) : Prop :=
  q ≤ l ∧ l ≤ 4 * A l

theorem first_hit (A : Nat → Nat) (q d : Nat)
    (hit : ∃ l ≤ d, eligible A q l) :
    ∃ l ≤ d, eligible A q l ∧ ∀ r < l, ¬eligible A q r := by
  induction d with
  | zero =>
    obtain ⟨l, hl, he⟩ := hit
    exact ⟨l, hl, he, fun r hr => by omega⟩
  | succ d ih =>
    by_cases old : ∃ l ≤ d, eligible A q l
    · obtain ⟨l, hl, he, hf⟩ := ih old
      exact ⟨l, by omega, he, hf⟩
    · obtain ⟨l, hl, he⟩ := hit
      exact ⟨l, hl, he, fun r hr er => old ⟨r, by omega, er⟩⟩

theorem capacity (A : Nat → Nat) (base : A 0 = 0)
    (step : ∀ r, A (r+1) ≤ A r + 1) (r : Nat) : A r ≤ r := by
  induction r with
  | zero => omega
  | succ r ih => have := step r; omega

theorem row_condition (A : Nat → Nat) (q l : Nat)
    (base : A 0 = 0) (step : ∀ r, A (r+1) ≤ A r + 1)
    (first : ∀ r < l, ¬eligible A q r) :
    ∀ r ≤ l, 2 * A r ≤ q + r := by
  intro r hr
  have bound := capacity A base step r
  by_cases small : r ≤ q
  · omega
  have p := first (r-1) (by omega)
  have h := step (r-1)
  rw [show r - 1 + 1 = r by omega] at h
  unfold eligible at p
  omega

theorem dichotomy (A : Nat → Nat) (q d : Nat)
    (base : A 0 = 0) (step : ∀ r, A (r+1) ≤ A r + 1) :
    (∀ r ≤ d, q+r ≤ 2 * (q+r+1-A r)) ∨
    ∃ l ≤ d, eligible A q l ∧ q+l ≤ 8 * A l ∧ ∀ r ≤ l, 2 * A r ≤ q + r := by
  by_cases hit : ∃ l ≤ d, eligible A q l
  · obtain ⟨l, hl, he, hf⟩ := first_hit A q d hit
    right
    refine ⟨l, hl, he, ?_, row_condition A q l base step hf⟩
    unfold eligible at he
    omega
  · left
    intro r hr
    have bound := capacity A base step r
    have h : ¬eligible A q r := fun e => hit ⟨r, hr, e⟩
    unfold eligible at h
    omega

/-- Active cumulative sums together with inactive shifts recover every shift. -/
theorem recover (active : Nat → Prop) (s t S T : Nat → Int) (d : Nat)
    (init : S 0 = T 0)
    (left : ∀ i < d, S (i+1) = S i + s i)
    (right : ∀ i < d, T (i+1) = T i + t i)
    (sums : ∀ i < d, active i → S (i+1) = T (i+1))
    (free : ∀ i < d, ¬active i → s i = t i) :
    ∀ i < d, s i = t i := by
  have all : ∀ i ≤ d, S i = T i := by
    intro i
    induction i with
    | zero => exact fun _ => init
    | succ i ih =>
      intro hi
      by_cases ha : active i
      · exact sums i hi ha
      rw [left i hi, right i hi, free i hi ha, ih (by omega)]
  intro i hi
  have h₁ := all i (by omega)
  have h₂ := all (i+1) hi
  rw [left i hi, right i hi] at h₂
  omega

#print axioms first_hit
#print axioms capacity
#print axioms row_condition
#print axioms dichotomy
#print axioms recover

end Dense
