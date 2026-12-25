import Mathlib.Data.Nat.Choose.Basic

/-!
# The numerical short-gap estimates

An input tree records a positive word of length n, its number z of two-piece
cuts counted with weights, and (at a nonconstant node) the pieces of one
minimal positive split of the prefix below its terminal maximum. The word
identities supplying the local slot bounds and the injection from refinements
to longer splits are combinatorial hypotheses. This file proves the induction
and the resulting cutoffs, with no global size hypothesis on any piece.
-/

namespace EndpointShort

abbrev Pieces := List (Nat × Nat)
def size (ps : Pieces) := (ps.map Prod.fst).sum
def total (ps : Pieces) := (ps.map Prod.snd).sum

/-- B and D are the counts at the minimal split and one refinement.
E records the additional internal cut after the first maximum. -/
inductive Proper : Nat → Nat → Prop where
  | flat {n : Nat} (hn : 1 ≤ n) : Proper n (n-1)
  | run {a B D E z : Nat} {ps : Pieces}
      (ha : 1 ≤ a) (ha' : a ≤ 3)
      (hq : 1 ≤ ps.length) (hq' : ps.length ≤ a+1)
      (child : ∀ i ∈ ps, Proper i.1 i.2)
      (hb : 1 ≤ B) (hd : total ps ≤ D)
      (he : ps.length = 1 → 2 ≤ a → 2 ≤ E)
      (hz : (a+1).choose (ps.length-1) * B + (a+1).choose ps.length * D + E ≤ z) :
      Proper (size ps + a) z

private theorem sum_bounds (ps : Pieces)
    (hp : ∀ i ∈ ps, 2*i.1 ≤ 3*i.2+2) : 2*size ps ≤ 3*total ps+2*ps.length := by
  induction ps with
  | nil => simp [size,total]
  | cons i ps ih =>
    specialize ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    have hi := hp i (by simp)
    simp only [size,total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem local_bound {k q a B D E z : Nat}
    (ha : 1 ≤ a) (ha' : a ≤ 3) (hq : 1 ≤ q) (hq' : q ≤ a+1)
    (hb : 1 ≤ B) (hd : 2*k ≤ 3*D+2*q) (he : q=1 → 2 ≤ a → 2 ≤ E)
    (hz : (a+1).choose (q-1) * B + (a+1).choose q * D + E ≤ z) :
    2*(k+a) ≤ 3*z+2 := by
  have a_cases : a=1 ∨ a=2 ∨ a=3 := by omega
  have q_cases : q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by omega
  rcases a_cases with rfl|rfl|rfl <;>
    rcases q_cases with rfl|rfl|rfl|rfl <;>
      simp [Nat.choose] at hz he <;> omega

theorem proper_bound {n z : Nat} (tr : Proper n z) : 2*n ≤ 3*z+2 := by
  induction tr with
  | flat hn => omega
  | @run a B D E z ps ha ha' hq hq' _ hb hd he hz ih =>
    have h := sum_bounds ps ih
    exact local_bound ha ha' hq hq' hb (by omega) he hz

#print axioms proper_bound


/-- The local lower slot bound when the prefix has minimum q ≤ a.
The two coefficients are B at split length q and D at length q+1. -/
def Short (a k q p : Nat) : Prop :=
  ∃ (ps : Pieces) (B D : Nat), size ps = k ∧ ps.length = q ∧
    1 ≤ q ∧ q ≤ a ∧ (∀ i ∈ ps, Proper i.1 i.2) ∧
    1 ≤ B ∧ total ps ≤ D ∧ (a+1).choose q * B + (a+1).choose (q+1) * D ≤ p

variable {k q p N : Nat}

theorem short_bound {a : Nat} (hs : Short a k q p) :
    1 ≤ q ∧ q ≤ a ∧
    3 * (a+1).choose q + (a+1).choose (q+1) * (2*k-2*q) ≤ 3*p := by
  obtain ⟨ps,B,D,rfl,rfl,hq,hq',hc,hb,hd,hp⟩ := hs
  have ht := sum_bounds ps (fun i hi => proper_bound (hc i hi))
  have hh : 2*size ps - 2*ps.length ≤ 3*D := by omega
  refine ⟨hq,hq',?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left 3 hp)
  rw [Nat.mul_add 3, ← Nat.mul_assoc 3, Nat.mul_left_comm 3 _ D]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hb) (Nat.mul_le_mul_left _ hh)

/-- At two terminal maxima, the floor in the cutoff is an exact natural division. -/
theorem gap_bound (hs : Short 2 k q p) :
    3 ≤ p ∧ 2*k+5 ≤ 3*p ∧ k ≤ (3*p-5)/2 := by
  obtain ⟨hq,hq',hb⟩ := short_bound hs
  rcases (show q=1 ∨ q=2 by omega) with rfl|rfl <;>
    simp [Nat.choose] at hb <;> omega

/-- For length 3N, a short prefix at three terminal maxima forces h ≥ 2N. -/
theorem triple_bound (hl : k+3 = 3*N) (hs : Short 3 k q p) : 2*N ≤ p := by
  obtain ⟨hq,hq',hb⟩ := short_bound hs
  rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl <;>
    simp [Nat.choose] at hb <;> omega

theorem terminal_order {v lead : Nat} (hl : k+3 = 3*N) (large : p < 2*N)
    (slots : Short 3 k (v+1) p ∨ (v = 3 ∧ lead = p)) : v = 3 ∧ lead = p := by
  exact slots.resolve_left (fun hs => Nat.not_le_of_gt large (triple_bound hl hs))

end EndpointShort
#print axioms EndpointShort.short_bound
#print axioms EndpointShort.gap_bound
#print axioms EndpointShort.triple_bound
#print axioms EndpointShort.terminal_order
