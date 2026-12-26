import WordUpperRefine
import WordUpperRuns

/-! A quantitative estimate on the two-piece coefficient of a positive
hare output. All bounds in this file concern the executable word functions. -/

namespace WordUpper
open GapSearch WordOrders WordSlots

variable {U T w : Word} {x : Nat}

private theorem before (a b c d : Nat) (hu : Below x U)
    (slot : ∀ V, Below x V → V ≠ [] →
      fertility 3 (V ++ T) = a*cuts 3 V 0 + b*cuts 3 V 1 + c*cuts 3 V 2 + d*cuts 3 V 3) :
    ((List.range (U.length-1)).map (part 3 0 (U++T))).sum =
      a*cuts 3 U 1 + b*cuts 3 U 2 + c*cuts 3 U 3 + d*cuts 3 U 4 := by
  change _ = a*((List.range (U.length-1)).map (part 3 0 U)).sum +
    b*((List.range (U.length-1)).map (part 3 1 U)).sum +
    c*((List.range (U.length-1)).map (part 3 2 U)).sum +
    d*((List.range (U.length-1)).map (part 3 3 U)).sum
  rw [← List.sum_map_mul_left,← List.sum_map_mul_left,← List.sum_map_mul_left,
    ← List.sum_map_mul_left,← List.sum_map_add,← List.sum_map_add,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hd : U.drop (i+1) ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_drop]
    omega
  have hU : Below x (U.drop (i+1)) := fun a ha => hu a (List.mem_of_mem_drop ha)
  dsimp only [part]
  rw [List.take_append_of_le_length (by omega : i+1 ≤ U.length),
    List.drop_append_of_le_length (by omega : i+1 ≤ U.length),
    show cuts 3 (U.drop (i+1) ++ T) 0 = fertility 3 (U.drop (i+1) ++ T) by rfl,
    slot _ hU hd]
  ring

private theorem after_first (hu : U ≠ []) (ht : T ≠ []) :
    ((List.range (U.length-1)).map (part 3 0 (U++x::T))).sum +
    fertility 3 U * fertility 3 (x::T) + fertility 3 (U++[x]) * fertility 3 T ≤
    cuts 3 (U++x::T) 1 := by
  have h := boundary 3 0 (A:=U++[x]) (by simp) ht
  have hn := List.length_pos_iff.mpr hu
  rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
    Nat.add_sub_cancel,show List.range U.length = List.range (U.length-1) ++ [U.length-1]
    by rw [← List.range_succ,show (U.length-1).succ = U.length by omega],List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton] at h
  have e : part 3 0 (U++x::T) (U.length-1) = fertility 3 U * fertility 3 (x::T) := by
    rw [part,Nat.sub_add_cancel hn,List.take_left,List.drop_left]
    rfl
  rw [e] at h
  exact h

theorem single_formula (hu : Below x U) (hn : U ≠ []) :
    fertility 3 (U++[x]) = 2*cuts 3 U 0 + cuts 3 U 1 :=
  (fibre_one hu).trans (card_slots2 3 U hn)

theorem double_formula (hu : Below x U) (hn : U ≠ []) :
    fertility 3 (U++[x,x]) = 3*cuts 3 U 0 + 3*cuts 3 U 1 + cuts 3 U 2 :=
  (fibre_two hu).trans (card_slots3 3 U hn)

theorem triple_formula (hu : Below x U) (hn : U ≠ []) :
    fertility 3 (U++[x,x,x]) = 4*cuts 3 U 0 + 6*cuts 3 U 1 + 4*cuts 3 U 2 + cuts 3 U 3 :=
  (hare_fibre hu).trans (card_slots4 3 U hn)

private theorem same2 (x : Nat) : fertility 3 [x,x] = 1 := by
  rw [show [x,x] = [] ++ [x,x] by rfl, fibre_two (by simp [Below]),slots3,empty_step,slots2,empty_step,
    WordFibres.card_fibre]
  rfl

private theorem same3 (x : Nat) : fertility 3 [x,x,x] = 1 := by
  rw [show [x,x,x] = [] ++ [x,x,x] by rfl, hare_fibre (by simp [Below]),slots4,empty_step,
    slots3,empty_step,slots2,empty_step,WordFibres.card_fibre]
  rfl

theorem first_one (hu : Below x U) (hn : U ≠ []) :
    cuts 3 U 0 + 2*cuts 3 U 1 + cuts 3 U 2 ≤ cuts 3 (U++[x]) 1 := by
  have h := boundary 3 0 hn (B:=[x]) (by simp)
  have h0 : cuts 3 [x] 0 = 1 := singleton 3 x
  rw [before 2 1 0 0 hu (fun V hv he => by simp [single_formula hv he]),h0,
    ← show cuts 3 U 0 = fertility 3 U by rfl] at h
  rw [show (0:Nat)+1 = 1 by rfl] at h
  omega

theorem first_two (hu : Below x U) (hn : U ≠ []) :
    3*cuts 3 U 0 + 4*cuts 3 U 1 + 3*cuts 3 U 2 + cuts 3 U 3 ≤ cuts 3 (U++[x,x]) 1 := by
  have h := after_first (x:=x) hn (T:=[x]) (by simp)
  rw [before 3 3 1 0 hu (fun V hv he => by simp [double_formula hv he]),same2,WordOrders.singleton,
    single_formula hu hn,← show cuts 3 U 0 = fertility 3 U by rfl] at h
  omega

theorem first_three (hu : Below x U) (hn : U ≠ []) :
    3*cuts 3 U 0 + 5*cuts 3 U 1 + 6*cuts 3 U 2 + 4*cuts 3 U 3 + cuts 3 U 4 ≤
      cuts 3 (U++[x,x,x]) 1 := by
  have h := after_first (x:=x) hn (T:=[x,x]) (by simp)
  rw [before 4 6 4 1 hu (fun V hv he => by simp [triple_formula hv he]),same3,same2,
    single_formula hu hn,← show cuts 3 U 0 = fertility 3 U by rfl] at h
  omega


private theorem base2 (x : Nat) : cuts 3 [x,x] 1 = 1 := by
  simp [cuts,List.range_succ,WordOrders.singleton]

private theorem base3 (x : Nat) : cuts 3 [x,x,x] 1 = 2 := by
  simp [cuts,List.range_succ,WordOrders.singleton,same2]

private theorem step_estimate {V : Word} (hu : Below x U) (hn : U ≠ [])
    (hr : ∀ j, 0 < cuts 3 U j → 2*U.length ≤ 3*cuts 3 U (j+1)+2*(j+1))
    (he : V=U++[x] ∨ V=U++[x,x] ∨ V=U++[x,x,x]) (hp : 0 < fertility 3 V) :
    2*V.length ≤ 3*cuts 3 V 1+2 := by
  have e0 : 0 < cuts 3 U 0 → 2*U.length ≤ 3*cuts 3 U 1 + 2 := hr 0
  have e1 : 0 < cuts 3 U 1 → 2*U.length ≤ 3*cuts 3 U 2 + 4 := hr 1
  have e2 : 0 < cuts 3 U 2 → 2*U.length ≤ 3*cuts 3 U 3 + 6 := hr 2
  have e3 : 0 < cuts 3 U 3 → 2*U.length ≤ 3*cuts 3 U 4 + 8 := hr 3
  rcases he with rfl|rfl|rfl
  · rw [single_formula hu hn] at hp
    have := first_one hu hn
    simp only [List.length_append,List.length_singleton]
    omega
  · rw [double_formula hu hn] at hp
    have := first_two hu hn
    simp only [List.length_append,List.length_cons,List.length_nil]
    by_cases h0 : 0 < cuts 3 U 0
    · specialize e0 h0; omega
    by_cases h1 : 0 < cuts 3 U 1
    · specialize e1 h1; omega
    by_cases h2 : 0 < cuts 3 U 2
    · specialize e2 h2; omega
    omega
  · rw [triple_formula hu hn] at hp
    have := first_three hu hn
    simp only [List.length_append,List.length_cons,List.length_nil]
    by_cases h0 : 0 < cuts 3 U 0
    · specialize e0 h0; omega
    by_cases h1 : 0 < cuts 3 U 1
    · specialize e1 h1; omega
    by_cases h2 : 0 < cuts 3 U 2
    · specialize e2 h2; omega
    omega

/-- The proper-cut estimate for a genuine word with multiplicities at most three. -/
theorem proper (w : Word) (hn : w ≠ []) (hb : Bounded w) (hp : 0 < fertility 3 w) :
    2*w.length ≤ 3*cuts 3 w 1 + 2 := by
  induction w using WellFounded.induction (measure (List.length (α:=Nat))).wf with
  | h w ih =>
    let x := w.max hn
    have hm : ∀ a ∈ w, a ≤ x := fun _ ha => List.le_max_of_mem ha
    have hx : 0 < w.count x := List.count_pos_iff.mpr (List.max_mem hn)
    have hx' := hb x
    obtain ⟨U,hu,he⟩ := positive_run hm (by omega) hp
    by_cases hz : U = []
    · subst U
      rcases he with e|e|e <;> rw [e] <;> simp [base2,base3]
    have hsmall : U.length < w.length ∧ Bounded U := by
      rcases he with he|he|he <;> rw [he] at hb ⊢ <;>
        exact ⟨by simp, (Bounded.append hb).1⟩
    refine step_estimate hu hz ?_ he hp
    intro j hj
    apply refine_positive 3 U.length _ j U hz (Nat.le_refl _) hsmall.2 hj
    exact fun A hA hl => ih A (Nat.lt_of_le_of_lt hl hsmall.1) hA

theorem refinement (w : Word) (hn : w ≠ []) (hb : Bounded w) (j : Nat)
    (hp : 0 < cuts 3 w j) : 2*w.length ≤ 3*cuts 3 w (j+1)+2*(j+1) :=
  refine_positive 3 w.length (fun A hA _ => proper A hA) j w hn (Nat.le_refl _) hb hp

end WordUpper
#print axioms WordUpper.proper
#print axioms WordUpper.refinement
