import WordUpperFibres

/-! Hare fibres for the two shorter terminal runs. -/
namespace WordUpper
open GapSearch WordFibres WordSlots WordPositive

variable {A B C w u : Word} {m x : Nat}

theorem hare1 (ha : Below x A) (hb : Below x B) :
    drain 3 [] (A ++ x::B) = drain 3 [] A ++ drain 3 [] B ++ [x] := by
  rw [step 3 _ ha (by simp), show feed 3 x [] = ([],[x]) by rfl]
  simp only [List.nil_append,finish 3 hb (t:=[x]) (by simp),List.append_assoc]

theorem hare2 (ha : Below x A) (hb : Below x B) (hc : Below x C) :
    drain 3 [] (A ++ x::(B ++ x::C)) =
    drain 3 [] A ++ drain 3 [] B ++ drain 3 [] C ++ [x,x] := by
  rw [step 3 _ ha (by simp), show feed 3 x [] = ([],[x]) by rfl]
  simp only [List.nil_append]
  rw [step 3 _ hb (by simp), show feed 3 x [x] = ([],[x,x]) by simp [feed]]
  simp only [List.nil_append,finish 3 hc (t:=[x,x]) (by simp),List.append_assoc]

theorem split_two (hm : ∀ a ∈ w, a ≤ x) (hn : w.count x = 1) :
    ∃ A B : Word, w = A ++ x::B ∧ Below x A ∧ Below x B := by
  obtain ⟨A,B,rfl,ha,hB,hb⟩ := split_first (n:=0) hm hn
  refine ⟨A,B,rfl,ha,?_⟩
  intro a h
  have := hB a h
  have he : a ≠ x := by rintro rfl; exact List.count_eq_zero.mp hb h
  omega

theorem split_three (hm : ∀ a ∈ w, a ≤ x) (hn : w.count x = 2) :
    ∃ A B C : Word, w = A ++ x::(B ++ x::C) ∧ Below x A ∧ Below x B ∧ Below x C := by
  obtain ⟨A,R,rfl,ha,hR,hr⟩ := split_first (n:=1) hm hn
  obtain ⟨B,C,rfl,hb,hc⟩ := split_two hR hr
  exact ⟨A,B,C,rfl,ha,hb,hc⟩

theorem fibre_one (hw : Below x w) :
    fertility 3 (w ++ [x]) = (slots2 3 w).card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => a.1 ++ x::a.2)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := two hw h
    exact mem_fibre.mpr ((hare1 ha hb).trans (by rw [mem_slots2.mp h]))
  · rintro ⟨a,b⟩ h ⟨p,q⟩ h' he
    exact Prod.ext (unique (two hw h).1 (two hw h').1 he).1
      (unique (two hw h).1 (two hw h').1 he).2
  · intro P h
    have hp := (conserves 3 P).symm
    have he := mem_fibre.mp h
    rw [he] at hp
    have hm : ∀ a ∈ P, a ≤ x := by
      intro a ha
      have hh := hp.mem_iff.mp ha
      simp at hh
      exact hh.elim (fun hz => (hw a hz).le) (fun e => e.le)
    obtain ⟨a,b,rfl,ha,hb⟩ := split_two hm (by simp [hp.count_eq,List.count_eq_zero.mpr hw.no])
    rw [hare1 ha hb] at he
    exact ⟨(a,b),mem_slots2.mpr (List.append_cancel_right he),rfl⟩

theorem fibre_two (hw : Below x w) :
    fertility 3 (w ++ [x,x]) = (slots3 3 w).card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => a.1 ++ x::(a.2.1 ++ x::a.2.2))
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc⟩ := three hw h
    exact mem_fibre.mpr ((hare2 ha hb hc).trans (by rw [mem_slots3.mp h]))
  · rintro ⟨a,b,c⟩ h ⟨p,q,r⟩ h' he
    obtain ⟨ha,hb,_⟩ := three hw h
    obtain ⟨hp,hq,_⟩ := three hw h'
    obtain ⟨e,f⟩ := unique ha hp he
    obtain ⟨g,i⟩ := unique hb hq f
    exact Prod.ext e (Prod.ext g i)
  · intro P h
    have hp := (conserves 3 P).symm
    have he := mem_fibre.mp h
    rw [he] at hp
    have hm : ∀ a ∈ P, a ≤ x := by
      intro a ha
      have hh := hp.mem_iff.mp ha
      simp at hh
      exact hh.elim (fun hz => (hw a hz).le) (fun e => e.le)
    obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := split_three hm (by simp [hp.count_eq,List.count_eq_zero.mpr hw.no])
    rw [hare2 ha hb hc] at he
    exact ⟨(a,b,c),mem_slots3.mpr (List.append_cancel_right he),rfl⟩

theorem positive_run (hm : ∀ a ∈ w, a ≤ x) (hn : w.count x = 1 ∨ w.count x = 2 ∨ w.count x = 3)
    (hf : 0 < fertility 3 w) :
    ∃ U : Word, Below x U ∧ (w=U++[x] ∨ w=U++[x,x] ∨ w=U++[x,x,x]) := by
  obtain ⟨y,rfl⟩ := (positive_fertility 3 w).mp hf
  have hy := conserves 3 y
  have hm' : ∀ a ∈ y, a ≤ x := fun a h => hm a (hy.mem_iff.mpr h)
  rcases hn with hn|hn|hn
  · obtain ⟨A,B,rfl,ha,hb⟩ := split_two hm' ((hy.count_eq x).symm.trans hn)
    exact ⟨_,Below.append.mpr ⟨ha.output _,hb.output _⟩,Or.inl (hare1 ha hb)⟩
  · obtain ⟨A,B,C,rfl,ha,hb,hc⟩ := split_three hm' ((hy.count_eq x).symm.trans hn)
    exact ⟨_,Below.append.mpr ⟨Below.append.mpr ⟨ha.output _,hb.output _⟩,hc.output _⟩,
      Or.inr (Or.inl (hare2 ha hb hc))⟩
  · obtain ⟨U,hU,h⟩ := positive_hare hm hn hf
    exact ⟨U,h,Or.inr (Or.inr hU)⟩

end WordUpper
#print axioms WordUpper.positive_run
#print axioms WordUpper.fibre_one
#print axioms WordUpper.fibre_two
