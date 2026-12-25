import WordCuts
import WordFibres

/-! Characterization of positive coefficients by simultaneous attainability
of all the consecutive output pieces. -/
namespace WordPositive
open GapSearch WordCuts WordFibres

theorem positive_fertility (m : Nat) (x : Word) :
    0 < fertility m x ↔ ∃ y, drain m [] y = x := by
  rw [← inputs_length,List.length_pos_iff]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨y,mem_inputs.mp hy⟩
  · rintro ⟨y,hy⟩ h
    have := mem_inputs.mpr hy
    rw [h] at this
    contradiction

private theorem positive_sum {α : Type} (f : α → Nat) (xs : List α) :
    0 < (xs.map f).sum ↔ ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_pos_iff_pos_or_pos,ih]
    simp

theorem positive_weight (m : Nat) (ps : List Word) :
    0 < weight m ps ↔ ∀ x ∈ ps, ∃ y, drain m [] y = x := by
  rw [weight,Nat.pos_iff_ne_zero,ne_eq,List.prod_eq_zero_iff]
  constructor
  · intro h x hx
    rw [← positive_fertility,Nat.pos_iff_ne_zero]
    exact fun e => h (List.mem_map.mpr ⟨x,hx,e⟩)
  · intro h hz
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hz
    exact (Nat.ne_of_gt ((positive_fertility m x).mpr (h x hx))) e

theorem positive_cuts (m j : Nat) (w : Word) (hw : w ≠ []) :
    0 < cuts m w j ↔ ∃ ps : List Word, ps.flatten = w ∧ ps.length = j+1 ∧
      ∀ x ∈ ps, x ≠ [] ∧ ∃ y, drain m [] y = x := by
  rw [cuts_eq_sum m w hw j,positive_sum]
  constructor
  · rintro ⟨ps,hp,h⟩
    obtain ⟨he,hl,hx⟩ := (mem_enumerate _ _ _).mp hp
    exact ⟨ps,he,hl,fun x h' => ⟨hx x h',(positive_weight _ _).mp h x h'⟩⟩
  · rintro ⟨ps,he,hl,h⟩
    exact ⟨ps,(mem_enumerate _ _ _).mpr ⟨he,hl,fun x hx => (h x hx).1⟩,
      (positive_weight _ _).mpr fun x hx => (h x hx).2⟩
end WordPositive

#print axioms WordPositive.positive_cuts
