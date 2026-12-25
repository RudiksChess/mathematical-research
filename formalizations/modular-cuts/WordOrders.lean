import GapSearch

/-! Degree and leading coefficient of the actual nonempty cut polynomial.
These facts ensure the finite ranges in the retention test do not lose an order. -/
namespace WordOrders
open GapSearch

theorem singleton (m a : ℕ) : fertility m [a] = 1 := by
  rw [fertility,show ([a].permutations'.eraseDups) = [[a]] by rfl]
  simp [drain,feed]

theorem vanishes (m j : ℕ) (w : Word) (hw : w ≠ []) (h : w.length ≤ j) :
    cuts m w j = 0 := by
  induction j generalizing w with
  | zero => simp at h; contradiction
  | succ j ih =>
    rw [cuts]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    have hd : (w.drop (i+1)).length = w.length - (i+1) := List.length_drop ..
    rw [ih _ (by intro h; rw [h] at hd; simp at hd; omega) (by omega),Nat.mul_zero]

theorem monic (m j : ℕ) (w : Word) (h : w.length = j+1) :
    cuts m w j = 1 := by
  induction j generalizing w with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
    exact singleton m a
  | succ j ih =>
    rw [cuts,h,Nat.add_sub_cancel,List.range_succ_eq_map,List.map_cons,List.sum_cons]
    have e : (w.drop (0+1)).length = j+1 := by rw [List.length_drop]; omega
    have e' : (w.take (0+1)).length = 1 := by rw [List.length_take]; omega
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp e'
    rw [ha,singleton,ih _ e,one_mul]
    suffices ∀ i ∈ List.range j, cuts m (w.drop (i.succ+1)) j = 0 by
      apply (add_eq_left : 1 + _ = (1 : Nat) ↔ _ = 0).mpr
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
      rw [this _ hk, Nat.mul_zero]
    intro i hi
    have := List.mem_range.mp hi
    have hd : (w.drop (i.succ+1)).length = w.length - (i.succ+1) := List.length_drop
    apply vanishes
    · intro hh; rw [hh] at hd; simp at hd; omega
    · omega

def First (m : ℕ) (w : Word) (t : ℕ) : Prop :=
  0 < cuts m w t ∧ ∀ j < t, cuts m w j = 0

theorem first_exists (m : ℕ) (w : Word) (hw : w ≠ []) :
    ∃! t, First m w t := by
  have hl : 0 < w.length := List.length_pos_iff.mpr hw
  have hex : ∃ j, 0 < cuts m w j := ⟨w.length-1, by rw [monic m _ w (by omega)]; decide⟩
  have he : First m w (Nat.find hex) := by
    refine ⟨Nat.find_spec hex,fun j hj => ?_⟩
    have := Nat.find_min hex hj
    omega
  refine ⟨_,he,fun a ha => ?_⟩
  exact le_antisymm (le_of_not_gt (fun h => (Nat.find_spec hex).ne' (ha.2 _ h)))
    (Nat.find_min' hex ha.1)

/-- No explicit restriction on t is needed. The search uses that vanishing
above the degree forces the order to be less than the gap length. -/
theorem retained_iff (p t : ℕ) :
    Retained (p,t) ↔
    ∃ w : Word, w ≠ [] ∧ w.length ≤ 2*p+3 ∧ (∀ a ∈ w, a < w.length) ∧
      (∀ a ∈ w, w.count a ≤ 3) ∧
      (∃ v < 2, First 3 w v) ∧ fertility 3 (w ++ [w.length,w.length]) = p ∧
      0 < fertility 2 w ∧ First 1 w t ∧ cuts 1 w t = 1 := by
  have hv (w : Word) : 0 < cuts 3 w 0 + cuts 3 w 1 ↔ ∃ v < 2, First 3 w v := by
    constructor
    · intro h
      by_cases h0 : cuts 3 w 0 = 0
      · exact ⟨1, by decide, by omega, fun j hj => by rwa [show j = 0 by omega]⟩
      · exact ⟨0, by decide, by omega, fun j hj => by omega⟩
    · rintro ⟨v,hh,ht,_⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl|rfl <;> omega
  have hempty (w : Word) : w.isEmpty = false ↔ w ≠ [] := by cases w <;> simp
  simp only [Retained,passes,Bool.and_eq_true,Bool.not_eq_true',hempty,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq,List.mem_range,hv]
  constructor
  · rintro ⟨w,hl,ha,_,⟨⟨⟨⟨⟨hw,hc⟩,he⟩,hp⟩,hm⟩,ho⟩,hz⟩
    exact ⟨w,hw,hl,ha,hc,he,hp,hm,⟨by omega,hz⟩,ho⟩
  · rintro ⟨w,hw,hl,ha,hc,he,hp,hm,⟨_,hz⟩,ho⟩
    have ht : t < w.length := by
      by_contra! h
      have := vanishes 1 t w hw h
      omega
    exact ⟨w,hl,ha,ht,⟨⟨⟨⟨⟨hw,hc⟩,he⟩,hp⟩,hm⟩,ho⟩,hz⟩

end WordOrders
#print axioms WordOrders.monic
#print axioms WordOrders.vanishes
#print axioms WordOrders.first_exists
#print axioms WordOrders.retained_iff
