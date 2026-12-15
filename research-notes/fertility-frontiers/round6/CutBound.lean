import Std

/-!
A certificate for the arithmetic implication in finite.md, Section 2.
A trace records (hare order, tortoise order, list of prime factors of the
leading hare coefficient, leading tortoise count). Lists need not be sorted.
The application to words, including the derivation of the transitions and
the interpretation of Atom, is a separate written argument.
-/
namespace CutBound

variable (Atom : Nat → Nat → Prop)

/-- Each factor on the left is paired with one allowed tortoise value. -/
inductive Paired : List Nat → Nat → Prop where
  | unit : Paired [] 1
  | step {p q ps z} : Atom p q → Paired ps z → Paired (p :: ps) (q * z)

variable {Atom}

theorem Paired.join {xs ys : List Nat} {x y : Nat}
    (a : Paired Atom xs x) (b : Paired Atom ys y) :
    Paired Atom (xs ++ ys) (x * y) := by
  induction a with
  | unit => simpa using b
  | step h _ ih => simpa [Nat.mul_assoc] using Paired.step h ih

/-- The six branches of the cut recurrence. The spare branches record
    a nonempty factor list since the relevant cut sum is at least two. -/
inductive Trace (Atom : Nat → Nat → Prop) : Nat → Nat → List Nat → Nat → Prop where
  | const : Trace Atom 0 0 [] 1
  | forced {h t ps q i j rs w} :
      Trace Atom h t ps q → Trace Atom i j rs w →
      Trace Atom (h+i+1) (t+j+1) (ps ++ rs) (q*w)
  | freshFull {h t ps q a w} :
      Trace Atom h t ps q → 1 ≤ a → a ≤ h → (1 ≤ t → w = q) →
      Trace Atom (h-a) (t-1) ps w
  | freshSpare {t p ps q} : Trace Atom 0 t (p :: ps) q
  | gapFull {h t ps q i j rs w b} :
      Trace Atom h t ps q → Trace Atom i j rs w → 1 ≤ b → b ≤ i →
      Trace Atom (h+(i-b)+1) (t+j) (ps ++ rs) (q*w)
  | gapSpare {h t ps q j p rs w} :
      Trace Atom h t ps q → (j = 0 → rs = [] → Atom p w) →
      Trace Atom (h+1) (t+j) (ps ++ (p :: rs)) (q*w)

theorem invariant {h t ps q} (a : Trace Atom h t ps q) :
    h ≤ t + ps.length ∧ (h = t + ps.length → Paired Atom ps q) := by
  induction a with
  | const => exact ⟨by decide, fun _ => .unit⟩
  | forced _ _ l r =>
    simp only [List.length_append]
    exact ⟨by omega, fun _ => (l.2 (by omega)).join (r.2 (by omega))⟩
  | freshFull _ ha hb same ih =>
    refine ⟨by omega, fun e => ?_⟩
    rw [same (by omega)]
    exact ih.2 (by omega)
  | freshSpare => simp
  | gapFull _ _ hb hi l r =>
    simp only [List.length_append]
    exact ⟨by omega, fun _ => (l.2 (by omega)).join (r.2 (by omega))⟩
  | @gapSpare h t ps q j p rs w _ eligible ih =>
    simp only [List.length_append, List.length_cons]
    refine ⟨by omega, fun e => ?_⟩
    have empty : rs = [] := List.length_eq_zero_iff.mp (by omega)
    have ok := eligible (by omega) empty
    subst rs
    have last : Paired Atom [p] w := by simpa using Paired.step ok (Paired.unit (Atom := Atom))
    exact (ih.2 (by simp at e; omega)).join last

/-- At the saturated root of a finite row, precisely k-1 factors survive. -/
theorem saturated {k t ps q} (a : Trace Atom k t ps q)
    (ht : t ≤ 1) (few : ps.length < k) :
    t = 1 ∧ ps.length + 1 = k ∧ Paired Atom ps q := by
  obtain ⟨bound, eq⟩ := invariant a
  exact ⟨by omega, by omega, eq (by omega)⟩

#print axioms invariant
#print axioms saturated
end CutBound
