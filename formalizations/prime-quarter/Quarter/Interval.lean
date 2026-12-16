import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic

/-!
Inclusive indices. W gives the letters, V the cumulative balance,
and K counts all lifts contained in the specified interval of the word.
The proof only needs the interface below, not a canonical tree encoding.
-/
namespace Quarter.Interval

structure Layout where
  W : ℕ → ℕ
  V : ℕ → ℤ
  K : ℕ → ℕ → ℕ
  node : ℕ → ℕ → Prop
  cap : ∀ {i j k}, i < j → j < k → W i = W j → W j ≠ W k
  step : ∀ i, V (i+1) ≤ V i + 1
  descent : ∀ i, W (i+1) < W i → V (i+1) ≤ V i
  extend : ∀ {a b c d}, a ≤ b → b ≤ c → c ≤ d → K b c ≤ K a d
  disjoint : ∀ {a k b}, a ≤ k → k < b → K a k + K (k+1) b ≤ K a b
  last : ∀ {l r}, node l r → ∀ i, l ≤ i → i ≤ r → W i ≤ W r
  balance : ∀ {l r}, node l r → V r - V l = (K l r : ℤ)
  split : ∀ {l r}, node l r → l < r → ∃ k, l ≤ k ∧ k < r ∧ node l k ∧
    (k+1 < r → node (k+1) (r-1)) ∧
    ((W k = W r) ∨ ((∀ i, l ≤ i → i < r → W i < W r) ∧
      (k+1 < r → W (k+1) < W k)))

variable (T : Layout)

/-- Left-aligned intervals ending at a maximum lose no lifts.
Any split inside such an interval must be at a descent. -/
theorem aligned {l r b : ℕ} (h : T.node l r) (hl : l ≤ b) (hb : b ≤ r)
    (hm : ∀ i, l ≤ i → i ≤ b → T.W i ≤ T.W b) :
    T.V b - T.V l ≤ (T.K l b : ℤ) := by
  by_cases e : b = r
  · subst r; exact (T.balance h).le
  obtain ⟨k,hk,hr,left,right,kind⟩ := T.split h (by omega)
  by_cases bk : b ≤ k
  · exact aligned left hl bk hm
  have hkr : k+1 < r := by omega
  have desc : T.W (k+1) < T.W k := by
    rcases kind with rep|⟨_,d⟩
    · have p := hm k hk (by omega)
      have q := T.last h b hl hb
      exact False.elim (T.cap (show k < b by omega) (show b < r by omega)
        (by omega) (by omega))
    exact d hkr
  have sub := aligned (right hkr) (show k+1 ≤ b by omega) (by omega)
    (fun i hi => hm i (by omega))
  have add := T.disjoint hk (show k < b by omega)
  have h₁ := T.balance left
  have h₂ := T.descent k desc
  omega
termination_by r - l

/-- The preceding letter condition needed for a spare. If the maximum
occurs twice in the interval, the cap forces that previous letter higher. -/
def Guard (a b : ℕ) : Prop :=
  (∀ i, a ≤ i → i ≤ b → T.W i ≤ T.W b) ∧
  (0 < a → T.W b ≤ T.W (a-1))

theorem no_cross {a b l k : ℕ} (hg : Guard T a b)
    (h : T.node l k) (hl : l < a) (hk : a ≤ k) (hb : k < b) : False := by
  have h₁ := T.last h (a-1) (by omega) (by omega)
  have h₂ := hg.1 k hk hb.le
  have h₃ := hg.2 (by omega)
  exact T.cap (show a-1 < k by omega) hb (by omega) (by omega)

/-- The spare-interval inequality. The loss is one only in the
left-overhang case at a repeated maximum. -/
theorem spare {l r a b : ℕ} (h : T.node l r) (hl : l ≤ a)
    (hab : a ≤ b) (hb : b ≤ r) (hg : Guard T a b) :
    T.V b - T.V a ≤ (T.K a b : ℤ) + 1 := by
  by_cases al : a = l
  · subst l
    have := aligned T h hab hb hg.1
    omega
  by_cases ab : a = b
  · subst b; omega
  obtain ⟨k,hk,hr,left,right,kind⟩ := T.split h (by omega)
  by_cases bk : b ≤ k
  · exact spare left hl hab bk hg
  have ka : k < a := by
    by_contra! ha
    exact no_cross T hg left (by omega) ha (by omega)
  have hkr : k+1 < r := by omega
  by_cases br : b < r
  · exact spare (right hkr) (by omega) hab (by omega) hg
  have eq : b = r := by omega
  subst r
  have h₁ := T.last h (a-1) (by omega) (by omega)
  have h₂ := hg.2 (by omega)
  have hx : k+1 = a := by
    rcases kind with rep | ⟨strict,_⟩
    · by_contra ne
      exact T.cap (show k < a-1 by omega) (show a-1 < b by omega)
        (by omega) (by omega)
    have := strict (a-1) (by omega) (by omega)
    omega
  have child := right hkr
  rw [hx] at child
  have h₃ := T.balance child
  have h₄ := T.step (b-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h₄
  have h₅ := T.extend (a:=a) (b:=a) (c:=b-1) (d:=b) le_rfl (by omega) (by omega)
  omega
termination_by r - l

end Quarter.Interval

namespace Quarter.Interval
variable (T : Layout)

/-- When the full-root path decreases balance by at least one, the
interval contains every lift. This is the only place that needs the
strict drop from a doubled maximum at the full root. -/
theorem localized {l r a b : ℕ} (h : T.node l r) (hl : l ≤ a)
    (hab : a ≤ b) (hb : b ≤ r) (hg : Guard T a b)
    (drop : T.V r - T.V l ≤ T.V b - T.V a - 1) :
    T.K a b = T.K l r := by
  have h₁ := spare T h hl hab hb hg
  have h₂ := T.balance h
  have h₃ := T.extend hl hab hb
  omega

end Quarter.Interval
