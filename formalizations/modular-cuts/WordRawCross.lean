import WordMiddleCross

/-! A middle crossing has three weak slots to the left of the first
maximum and one independent input for the gap to its right. -/
namespace WordMiddle
open GapSearch WordFibres WordSlots WordUpper

variable {A B : Word} {x : Nat}

theorem separated_count (ha : Below x A) (hb : Below x B) :
    fertility 2 (A ++ [x] ++ (B ++ [x,x])) =
      (slots3 2 A).card * fertility 2 B := by
  rw [← card_fibre,← card_fibre 2 B,← Finset.card_product,eq_comm]
  apply Finset.card_bij (fun a _ => join4 x a.1.1 a.1.2.1 a.1.2.2 a.2)
  · rintro ⟨⟨u,v,w⟩,q⟩ h
    obtain ⟨hs,hf⟩ := Finset.mem_product.mp h
    obtain ⟨hu,hv,hw⟩ := three ha hs
    have he := mem_fibre.mp hf
    have hq : Below x q := Below.input (m:=2) (by rw [he]; exact hb)
    apply mem_fibre.mpr
    change drain 2 [] (join4 x u v w q) = _
    rw [middle hu hv hw hq,mem_slots3.mp hs,he,List.append_assoc A [x]]
    rfl
  · rintro ⟨⟨u,v,w⟩,q⟩ h ⟨⟨u',v',w'⟩,q'⟩ h' he
    obtain ⟨hu,hv,hw⟩ := three ha (Finset.mem_product.mp h).1
    obtain ⟨hu',hv',hw'⟩ := three ha (Finset.mem_product.mp h').1
    change join4 x u v w q = join4 x u' v' w' q' at he
    obtain ⟨e,f⟩ := unique hu hu' he
    obtain ⟨g,i⟩ := unique hv hv' f
    obtain ⟨j,k⟩ := unique hw hw' i
    rw [e,g,j,k]
  · intro P hp
    have he := mem_fibre.mp hp
    have perm := (conserves 2 P).symm
    rw [he] at perm
    have hm : ∀ a ∈ P, a ≤ x := by
      intro a h
      have hh := perm.mem_iff.mp h
      simp only [List.mem_append,List.mem_cons,
        List.not_mem_nil,or_false,or_self] at hh
      rcases hh with (h|rfl)|(h|rfl)
      · exact (ha _ h).le
      · exact le_rfl
      · exact (hb _ h).le
      · exact le_rfl
    have hn : P.count x = 3 := by
      simp [perm.count_eq,List.count_append,List.count_eq_zero.mpr ha.no,
        List.count_eq_zero.mpr hb.no]
    obtain ⟨u,v,w,q,rfl,hu,hv,hw,hq⟩ := split_four hm hn
    rw [middle hu hv hw hq,List.append_assoc A [x]] at he
    have hpre := Below.append.mpr ⟨Below.append.mpr ⟨hu.output 2,hv.output 2⟩,hw.output 2⟩
    obtain ⟨e,f⟩ := unique hpre ha he
    exact ⟨((u,v,w),q),Finset.mem_product.mpr
      ⟨mem_slots3.mpr e,mem_fibre.mpr (List.append_cancel_right f)⟩,rfl⟩

end WordMiddle
#print axioms WordMiddle.separated_count
