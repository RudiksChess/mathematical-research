import GapBudget
import Mathlib.Data.Nat.Factors

/-! An executable specification of the finite optimization at a general h.
No primality oracle, preselected list or supplied optimum is used.
This enumerator favors a short correctness proof over efficiency. -/

open GapBudget

namespace GapSearch
abbrev Word := List Nat

/-- Stack head is top. On equality at capacity m>0, pop once before retrying. -/
def feed (m a : Nat) : Word → Word × Word
  | [] => ([], [a])
  | b :: bs =>
    if b < a ∨ (b = a ∧ (bs.take (m-1)).length = m-1 ∧
      (bs.take (m-1)).all (· == a)) then
      let t := feed m a bs
      (b :: t.1, t.2)
    else ([], a :: b :: bs)

def drain (m : Nat) (stack : Word) : Word → Word
  | [] => stack
  | a :: w => let t := feed m a stack; t.1 ++ drain m t.2 w

def fertility (m : Nat) (w : Word) : Nat :=
  (w.permutations'.eraseDups.filter fun x => drain m [] x == w).length

/-- Coefficients of the nonempty cut polynomial. -/
def cuts (m : Nat) (w : Word) : Nat → Nat
  | 0 => fertility m w
  | j+1 => ((List.range (w.length-1)).map fun i =>
      fertility m (w.take (i+1)) * cuts m (w.drop (i+1)) j).sum

def passes (g : Gap) (w : Word) : Bool :=
  let x := w.length
  !w.isEmpty && w.all (fun a => decide (w.count a ≤ 3)) &&
  (decide (0 < cuts 3 w 0 + cuts 3 w 1)) &&
  fertility 3 (w ++ [x,x]) == g.1 && decide (0 < fertility 2 w) &&
  cuts 1 w g.2 == 1 && (List.range g.2).all (fun i => cuts 1 w i == 0)

/-- Ranks are zero-based. Unused symbols are harmless. -/
def Retained (g : Gap) : Prop :=
  ∃ w : Word, w.length ≤ 2*g.1+3 ∧ (∀ a ∈ w, a < w.length) ∧ g.2 < w.length ∧
    passes g w = true

def lists {α : Type} (s : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => s.flatMap fun x => (lists s n).map (x :: ·)

theorem lists_spec {α : Type} (s : List α) (n : Nat) (w : List α) :
    w ∈ lists s n ↔ w.length = n ∧ ∀ x ∈ w, x ∈ s := by
  induction n generalizing w with
  | zero => cases w <;> simp [lists]
  | succ n ih =>
    cases w with
    | nil => simp [lists]
    | cons x w =>
      simp [lists, ih, and_comm, and_left_comm, and_assoc]

def retained? (g : Gap) : Bool :=
  (List.range (2*g.1+4)).any (fun n =>
    decide (g.2 < n) && (lists (List.range n) n).any (passes g))

theorem retained_spec (g : Gap) : retained? g = true ↔ Retained g := by
  simp only [retained?, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, lists_spec]
  constructor
  · rintro ⟨n,hn,ht,w,⟨hw,hw'⟩,hp⟩
    exact ⟨w,by omega,by rwa [hw],by omega,hp⟩
  · rintro ⟨w,hw,ha,ht,hp⟩
    exact ⟨w.length,by omega,ht,w,⟨rfl,ha⟩,hp⟩

instance (g : Gap) : Decidable (Retained g) :=
  decidable_of_iff _ (retained_spec g)

def Ω (h : Nat) := h.primeFactorsList.length

def alphabet (h : Nat) : List Gap :=
  (List.range (h+1)).flatMap fun p =>
    (List.range (2*p+3)).map fun t => (p,t)

theorem dvd_of_entry {gs : List Gap} {g : Gap} (hg : g ∈ gs) : g.1 ∣ product gs := by
  induction gs with
  | nil => simp at hg
  | cons a l ih =>
    rw [product]
    rcases List.mem_cons.mp hg with h|h
    · subst a; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem finite_alphabet {h : Nat} (hp : 0<h) {gs : List Gap}
    (hf : Feasible Retained Ω h gs) (g : Gap) (hg : g ∈ gs) : g ∈ alphabet h := by
  have h1 := Nat.le_of_dvd hp (dvd_trans (dvd_of_entry hg) hf.2.1)
  obtain ⟨w, hw, _, ht, _⟩ := (hf.1 g hg).2
  exact List.mem_flatMap.mpr ⟨g.1,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨g.2,List.mem_range.mpr (by omega),rfl⟩⟩

def valid (h : Nat) (gs : List Gap) : Bool :=
  decide (product gs ∣ h) && decide (cost Ω gs ≤ Ω h - 2) &&
    gs.all (fun g => decide (3 ≤ g.1) && retained? g)

theorem valid_spec (h : Nat) (gs : List Gap) :
    valid h gs = true ↔ Feasible Retained Ω h gs := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, retained_spec,
    Feasible, and_comm, and_assoc]

def possible (h r : Nat) := (lists (alphabet h) r).any (valid h)

theorem possible_spec {h : Nat} (hh : 0 < h) (r : Nat) :
    possible h r = true ↔ ∃ gs, Feasible Retained Ω h gs ∧ gs.length = r := by
  simp only [possible, List.any_eq_true, lists_spec, valid_spec]
  constructor
  · rintro ⟨gs,⟨hl,_⟩,hf⟩; exact ⟨gs,hf,hl⟩
  · rintro ⟨gs,hf,hl⟩; exact ⟨gs,⟨hl,finite_alphabet hh hf⟩,hf⟩

def optimum (h : Nat) : Nat :=
  Nat.findGreatest (fun r => possible h r = true) h

theorem optimum_spec {h : Nat} (hh : 0<h) : Optimum Retained Ω h (optimum h) := by
  have h0 : possible h 0 = true := by
    apply (possible_spec hh 0).mpr
    exact ⟨[], by simp [Feasible,product,cost],rfl⟩
  constructor
  · exact (possible_spec hh _).mp (Nat.findGreatest_spec (P := fun r => possible h r = true) (Nat.zero_le h) h0)
  · intro gs hf
    have le : gs.length ≤ h := upper hh (Nat.lt_pow_self (by decide : 1 < 3) |>.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ h))) gs hf
    exact Nat.le_findGreatest le ((possible_spec hh _).mpr ⟨gs,hf,rfl⟩)

theorem singleton : Retained (3,0) := by
  refine ⟨[0], by decide, ?_, by decide, ?_⟩
  · simp
  · decide +kernel

theorem families (r : Nat) : optimum (3^r) = r ∧ optimum (2*3^r) = r := by
  have three : Ω 3 = 1 := by rw [Ω,Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]; rfl
  have eq : ∀ h r, 0 < h → Optimum Retained Ω h r → optimum h = r := by
    intro h k hp hk
    obtain ⟨a,ha,ea⟩ := hk.1
    obtain ⟨b,hb,eb⟩ := (optimum_spec hp).1
    exact le_antisymm (eb ▸ hk.2 b hb) (ea ▸ (optimum_spec hp).2 a ha)
  have hp : 0 < 3^r := Nat.pow_pos (by decide)
  exact ⟨eq _ _ hp (powers singleton three r).1,eq _ _ (by omega) (powers singleton three r).2⟩

end GapSearch
#print axioms GapSearch.optimum_spec
#print axioms GapSearch.families
