import GapSearch

/-!
# From the coefficient recurrence to consecutive cuts

Generate each ordered cut of an actual word once, including when letters repeat.
The weight of a cut is the product of the stack fertilities of its pieces.
-/
namespace WordCuts
open GapSearch

/-- The index j counts separators, so the cut has j+1 nonempty pieces. -/
def enumerate (w : Word) : Nat → List (List Word)
  | 0 => if w = [] then [] else [[w]]
  | j+1 => (List.range (w.length-1)).flatMap fun i =>
      (enumerate (w.drop (i+1)) j).map (w.take (i+1) :: ·)

theorem mem_enumerate (w : Word) (j : Nat) (ps : List Word) :
    ps ∈ enumerate w j ↔ ps.flatten = w ∧ ps.length = j+1 ∧ ∀ x ∈ ps, x ≠ [] := by
  induction j generalizing w ps with
  | zero =>
    cases ps with
    | nil => simp [enumerate]
    | cons x xs =>
      cases xs with
      | nil =>
        by_cases hw : w = []
        · simp [enumerate, hw, and_not_self]
        · simp [enumerate, hw]
          exact fun h => h ▸ hw
      | cons y ys => by_cases hw : w = [] <;> simp [enumerate, hw]
  | succ j ih =>
    rw [enumerate]
    constructor
    · intro h
      obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp h
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hi'
      obtain ⟨hfl,hlen,hne⟩ := (ih _ _).mp hy
      refine ⟨by rw [List.flatten_cons,hfl,List.take_append_drop],
        by rw [List.length_cons,hlen], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · have hi' := List.mem_range.mp hi
        apply List.ne_nil_of_length_pos
        rw [List.length_take]
        omega
      · exact hne _ hx
    · rintro ⟨hfl,hlen,hne⟩
      cases ps with
      | nil => simp at hlen
      | cons x xs =>
        rw [List.length_cons] at hlen
        have hx := List.length_pos_iff.mpr (hne x (List.mem_cons_self ..))
        have hs : 0 < xs.flatten.length := by
          cases xs with
          | nil => simp at hlen
          | cons y ys =>
            have hy := List.length_pos_iff.mpr (hne y (by simp))
            rw [List.flatten_cons,List.length_append]
            omega
        have hx' : x.length-1+1 = x.length := by omega
        rw [List.flatten_cons] at hfl
        subst w
        apply List.mem_flatMap.mpr
        refine ⟨x.length-1,List.mem_range.mpr ?_,?_⟩
        · rw [List.length_append]
          omega
        · rw [hx',List.take_left,List.drop_left]
          exact List.mem_map.mpr ⟨xs,(ih _ _).mpr
            ⟨rfl,by omega,fun a ha => hne a (List.mem_cons_of_mem _ ha)⟩,rfl⟩

/-- The length of the first piece determines the branch taken. -/
theorem nodup_enumerate (w : Word) (j : Nat) : (enumerate w j).Nodup := by
  induction j generalizing w with
  | zero => by_cases h : w = [] <;> simp [enumerate,h]
  | succ j ih =>
    rw [enumerate,List.nodup_flatMap]
    constructor
    · intro i _
      exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
    · apply List.nodup_range.pairwise_of_forall_ne
      intro i hi k hk hne
      apply List.disjoint_left.mpr
      intro ps hpi hpk
      obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hpi
      obtain ⟨ys,_,heq⟩ := List.mem_map.mp hpk
      have e := congrArg List.length (List.cons.inj heq).1
      rw [List.length_take,List.length_take] at e
      have := List.mem_range.mp hi
      have := List.mem_range.mp hk
      omega

def weight (m : Nat) (ps : List Word) : Nat := (ps.map (fertility m)).prod

private theorem sum_flatMap {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- Exact sum over ordered consecutive cuts, for every coefficient. -/
theorem cuts_eq_sum (m : Nat) (w : Word) (hw : w ≠ []) (j : Nat) :
    cuts m w j = ((enumerate w j).map (weight m)).sum := by
  induction j generalizing w with
  | zero => simp [cuts,enumerate,hw,weight]
  | succ j ih =>
    rw [cuts,enumerate,List.map_flatMap,sum_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have h : w.drop (i+1) ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [List.length_drop]
      have := List.mem_range.mp hi
      omega
    rw [ih _ h,List.map_map]
    exact (List.sum_map_mul_left _ (weight m) (fertility m (w.take (i+1)))).symm

end WordCuts
#print axioms WordCuts.mem_enumerate
#print axioms WordCuts.nodup_enumerate
#print axioms WordCuts.cuts_eq_sum
