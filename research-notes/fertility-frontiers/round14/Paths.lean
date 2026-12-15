import Std

/-! Discrete part of two path arguments. Heights are integers. -/
namespace Paths

def walk : Int → List Int → Prop
  | h, [] => h = 0
  | h, k :: ks => 0 ≤ h ∧ walk (h+k-1) ks

def prefixes (h : Int) (ks : List Int) : Prop :=
  ∀ xs ys : List Int, ks = xs ++ ys → 0 ≤ h + xs.sum - (xs.length : Int)

theorem walk_iff (h : Int) (ks : List Int) :
    walk h ks ↔ prefixes h ks ∧ h + ks.sum = (ks.length : Int) := by
  induction ks generalizing h with
  | nil =>
    simp [walk, prefixes]
    omega
  | cons k ks ih =>
    rw [walk, ih]
    simp only [List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    constructor
    · rintro ⟨hh, hp, hs⟩
      refine ⟨?_, by omega⟩
      intro xs ys eq
      cases xs with
      | nil => simpa using hh
      | cons a xs =>
        simp only [List.cons_append, List.cons.injEq] at eq
        have hx := hp xs ys eq.2
        simp only [List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
        omega
    · rintro ⟨hp, hs⟩
      refine ⟨by simpa using hp [] (k :: ks) rfl, ?_, by omega⟩
      intro xs ys eq
      have hx := hp (k :: xs) ys (by simp [eq])
      simp only [List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one] at hx
      omega

theorem zeros (m : Nat) : walk m (List.replicate m 0) := by
  induction m with
  | zero => simp [walk]
  | succ n ih =>
    rw [List.replicate_succ, walk]
    exact ⟨by omega, by simpa using ih⟩

/-- The crossing letter c can retain arbitrary unforced degrees.
Only earlier prefixes need lower bounds. -/
theorem force_tail (xs : List Int) (c : Int) (m : Nat) (h : Int)
    (hp : prefixes h xs)
    (he : h + xs.sum + c = (xs.length : Int) + 1 + m) :
    walk h (xs ++ c :: List.replicate m 0) := by
  induction xs generalizing h with
  | nil =>
    have hz := hp [] [] rfl
    simp only [List.sum_nil, List.length_nil, Int.natCast_zero] at hz he
    simp only [List.nil_append, walk]
    exact ⟨by omega, by rw [show h + c - 1 = (m : Int) by omega]; exact zeros m⟩
  | cons a xs ih =>
    rw [List.cons_append, walk]
    refine ⟨by simpa using hp [] (a :: xs) rfl, ih (h+a-1) ?_ ?_⟩
    · intro p q e
      have hx := hp (a :: p) q (by simp [e])
      simp only [List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one] at hx
      omega
    · simp only [List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one] at he
      omega

/-- Possible orders mod p for a sequence of side factors.
Only the one-step inequality v' ≥ v + e - 1 is required. -/
inductive Orders : Nat → List Nat → Nat → Prop
  | nil (v : Nat) : Orders v [] v
  | step {v e w u : Nat} {es : List Nat} :
      v + e ≤ w + 1 → Orders w es u → Orders v (e :: es) u

theorem order_budget {v u : Nat} {es : List Nat} (h : Orders v es u) :
    v + es.sum ≤ u + es.length := by
  induction h with
  | nil => simp
  | step _ _ ih =>
    rw [List.sum_cons, List.length_cons]
    omega

theorem unit_budget {v u : Nat} {es : List Nat}
    (h : Orders v es u) (hu : u ≤ 1) : es.sum ≤ es.length + 1 := by
  have := order_budget h
  omega

end Paths
#print axioms Paths.walk_iff
#print axioms Paths.zeros
#print axioms Paths.force_tail
#print axioms Paths.order_budget
#print axioms Paths.unit_budget
