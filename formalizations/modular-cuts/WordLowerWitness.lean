import WordLowerRelabel

namespace WordLower
open GapSearch GapBudget

/-- Compress a possibly sparse ranked witness. The fresh maximum is sent
to the supplied upper label, as required by the executable test. -/
theorem compressBelow (w : Word) (top : ℕ) (hw : w ≠ []) (hb : ∀ x ∈ w, x < top)
    (hm : ∀ x ∈ w, w.count x ≤ 3) :
    ∃ (B : Packed) (f : ℕ → ℕ), StrictMono f ∧ B.w.map f = w ∧
      f B.n = top ∧ B.n ≤ w.length := by
  let s := w.toFinset
  let e := s.orderIsoOfFin rfl
  let f (i : ℕ) := if h : i < s.card then (e ⟨i,h⟩).val else top + (i-s.card)
  have hf : StrictMono f := by
    intro i j hij
    unfold f
    split
    next hi =>
      split
      next hj => exact e.strictMono (show (⟨i,hi⟩ : Fin s.card) < ⟨j,hj⟩ from hij)
      next =>
        have hv := hb _ (List.mem_toFinset.mp (e ⟨i,hi⟩).property)
        omega
    next hi => rw [dif_neg (by omega : ¬ j < s.card)]; omega
  have hmem (x : ℕ) (hx : x ∈ w) : ∃ i, f i = x := by
    let v : ↥s := ⟨x,List.mem_toFinset.mpr hx⟩
    refine ⟨(e.symm v).val,?_⟩
    unfold f
    rw [dif_pos (e.symm v).isLt]
    exact congrArg Subtype.val (e.apply_symm_apply v)
  let b := w.map (Function.invFun f)
  have hmap : b.map f = w := by
    unfold b
    rw [List.map_map]
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro x hx
    obtain ⟨i,rfl⟩ := hmem x hx
    exact congrArg f (Function.leftInverse_invFun hf.injective i)
  have fit : Fits b s.card := by
    intro x
    have c := List.count_map_of_injective b f hf.injective x
    rw [hmap] at c
    rw [← c]
    split
    next hx =>
      have hfx : f x ∈ w := by
        unfold f
        rw [dif_pos hx]
        exact List.mem_toFinset.mp (e ⟨x,hx⟩).property
      exact ⟨List.count_pos_iff.mpr hfx,hm _ hfx⟩
    next hx =>
      apply List.count_eq_zero.mpr
      intro h
      have he := hb _ h
      unfold f at he
      rw [dif_neg hx] at he
      omega
  have hp : 0 < s.card := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hw
    exact Finset.card_pos.mpr ⟨x,List.mem_toFinset.mpr hx⟩
  exact ⟨⟨b,s.card,hp,fit⟩,f,hf,hmap,by change f s.card = _; simp [f],
    List.toFinset_card_le w⟩

theorem compress (w : Word) (hw : w ≠ []) (hb : ∀ x ∈ w, x < w.length)
    (hm : ∀ x ∈ w, w.count x ≤ 3) :
    ∃ (B : Packed) (f : ℕ → ℕ), StrictMono f ∧ B.w.map f = w ∧
      f B.n = w.length ∧ B.n ≤ w.length :=
  compressBelow w w.length hw hb hm

structure Witness (g : Gap) where
  B : Packed
  bound : B.n ≤ 2*g.1+3
  shortGap : 0 < cuts 3 B.w 0 + cuts 3 B.w 1
  hare : fertility 3 (B.w ++ [B.n,B.n]) = g.1
  middle : 0 < fertility 2 B.w
  leading : cuts 1 B.w g.2 = 1
  earlier : ∀ j < g.2, cuts 1 B.w j = 0

theorem witness {g : Gap} (h : Retained g) : Nonempty (Witness g) := by
  obtain ⟨w,hl,hb,_,hp⟩ := h
  simp only [passes,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq,List.mem_range] at hp
  obtain ⟨⟨⟨⟨⟨⟨hw,hm⟩,hs⟩,hh⟩,hm'⟩,he⟩,he'⟩ := hp
  obtain ⟨B,f,hf,hmap,hmax,hn⟩ := compress w (by intro e; rw [e] at hw; contradiction) hb hm
  refine ⟨⟨B,hn.trans hl,?_,?_,?_,?_,?_⟩⟩
  · rwa [← cuts_map hf 3 B.w 0,← cuts_map hf 3 B.w 1,hmap]
  · rw [← fertility_map hf,List.map_append,hmap,List.map_cons,List.map_cons,hmax,List.map_nil]
    exact hh
  · rwa [← fertility_map hf,hmap]
  · rwa [← cuts_map hf,hmap]
  · intro j hj
    rw [← cuts_map hf,hmap]
    exact he' _ hj
end WordLower
#print axioms WordLower.witness
