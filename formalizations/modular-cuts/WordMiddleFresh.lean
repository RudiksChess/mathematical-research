import WordUpperRuns
import WordUpperRefine

/-! The fresh maximum at capacity two has two slots for a single copy
and three slots for either a pair or a triple. -/
namespace WordMiddle
open GapSearch WordOrders WordFibres WordSlots WordPositive WordUpper

variable {A B C w : Word} {x : Nat}

theorem one (ha : Below x A) (hb : Below x B) :
    drain 2 [] (A ++ x::B) = drain 2 [] A ++ drain 2 [] B ++ [x] := by
  rw [WordUpper.step 2 _ ha (by simp), show feed 2 x [] = ([],[x]) by rfl]
  simp only [List.nil_append,finish 2 hb (t:=[x]) (by simp),List.append_assoc]

theorem two (ha : Below x A) (hb : Below x B) (hc : Below x C) :
    drain 2 [] (A ++ x::(B ++ x::C)) =
    drain 2 [] A ++ drain 2 [] B ++ drain 2 [] C ++ [x,x] := by
  rw [WordUpper.step 2 _ ha (by simp), show feed 2 x [] = ([],[x]) by rfl]
  simp only [List.nil_append]
  rw [WordUpper.step 2 _ hb (by simp), show feed 2 x [x] = ([],[x,x]) by simp [feed]]
  simp only [List.nil_append,finish 2 hc (t:=[x,x]) (by simp),List.append_assoc]

theorem fibre_single (hw : Below x w) :
    fertility 2 (w ++ [x]) = (slots2 2 w).card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => a.1 ++ x::a.2)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := WordUpper.two hw h
    exact mem_fibre.mpr ((one ha hb).trans (by rw [mem_slots2.mp h]))
  · rintro ⟨a,b⟩ h ⟨p,q⟩ h' he
    exact Prod.ext (unique (WordUpper.two hw h).1 (WordUpper.two hw h').1 he).1
      (unique (WordUpper.two hw h).1 (WordUpper.two hw h').1 he).2
  · intro P h
    have hp := (conserves 2 P).symm
    have he := mem_fibre.mp h
    rw [he] at hp
    have hm : ∀ a ∈ P, a ≤ x := by
      intro a ha
      have hh := hp.mem_iff.mp ha
      simp at hh
      exact hh.elim (fun hz => (hw a hz).le) (fun e => e.le)
    obtain ⟨a,b,rfl,ha,hb⟩ := split_two hm (by simp [hp.count_eq,List.count_eq_zero.mpr hw.no])
    rw [one ha hb] at he
    exact ⟨(a,b),mem_slots2.mpr (List.append_cancel_right he),rfl⟩

theorem fibre_double (hw : Below x w) :
    fertility 2 (w ++ [x,x]) = (slots3 2 w).card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => a.1 ++ x::(a.2.1 ++ x::a.2.2))
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc⟩ := three hw h
    exact mem_fibre.mpr ((two ha hb hc).trans (by rw [mem_slots3.mp h]))
  · rintro ⟨a,b,c⟩ h ⟨p,q,r⟩ h' he
    obtain ⟨ha,hb,_⟩ := three hw h
    obtain ⟨hp,hq,_⟩ := three hw h'
    obtain ⟨e,f⟩ := unique ha hp he
    obtain ⟨g,i⟩ := unique hb hq f
    exact Prod.ext e (Prod.ext g i)
  · intro P h
    have hp := (conserves 2 P).symm
    have he := mem_fibre.mp h
    rw [he] at hp
    have hm : ∀ a ∈ P, a ≤ x := by
      intro a ha
      have hh := hp.mem_iff.mp ha
      simp at hh
      exact hh.elim (fun hz => (hw a hz).le) (fun e => e.le)
    obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := split_three hm (by simp [hp.count_eq,List.count_eq_zero.mpr hw.no])
    rw [two ha hb hc] at he
    exact ⟨(a,b,c),mem_slots3.mpr (List.append_cancel_right he),rfl⟩

theorem single_formula (hu : Below x w) (hn : w ≠ []) :
    fertility 2 (w++[x]) = 2*cuts 2 w 0 + cuts 2 w 1 :=
  (fibre_single hu).trans (card_slots2 2 w hn)

theorem double_formula (hu : Below x w) (hn : w ≠ []) :
    fertility 2 (w++[x,x]) = 3*cuts 2 w 0 + 3*cuts 2 w 1 + cuts 2 w 2 :=
  (fibre_double hu).trans (card_slots3 2 w hn)

theorem triple_formula (hu : Below x w) (hn : w ≠ []) :
    fertility 2 (w++[x,x,x]) = 3*cuts 2 w 0 + 3*cuts 2 w 1 + cuts 2 w 2 :=
  (middle_fibre hu).trans (card_slots3 2 w hn)

private theorem first_piece {U : Word} {a : Nat}
    (hu : Below x U) (hn : U ≠ []) (ha : a ≤ 3)
    (hp : 0 < fertility 2 (U ++ List.replicate a x)) :
    ∃ i, i ≤ min a 2 ∧ 0 < cuts 2 U i := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [List.replicate_zero,List.append_nil] at hp
    exact ⟨0,by omega,hp⟩
  · change 0 < fertility 2 (U++[x]) at hp
    rw [single_formula hu hn] at hp
    by_cases h : 0 < cuts 2 U 0
    · exact ⟨0,by omega,h⟩
    exact ⟨1,by omega,by omega⟩
  · change 0 < fertility 2 (U++[x,x]) at hp
    rw [double_formula hu hn] at hp
    by_cases h : 0 < cuts 2 U 0
    · exact ⟨0,by omega,h⟩
    by_cases h' : 0 < cuts 2 U 1
    · exact ⟨1,by omega,h'⟩
    exact ⟨2,by omega,by omega⟩
  · change 0 < fertility 2 (U++[x,x,x]) at hp
    rw [triple_formula hu hn] at hp
    by_cases h : 0 < cuts 2 U 0
    · exact ⟨0,by omega,h⟩
    by_cases h' : 0 < cuts 2 U 1
    · exact ⟨1,by omega,h'⟩
    exact ⟨2,by omega,by omega⟩

theorem fresh_positive {U : Word} {x a j : Nat}
    (hu : Below x U) (hn : U ≠ []) (ha : a ≤ 3)
    (hp : 0 < cuts 2 (U ++ List.replicate a x) j) :
    ∃ i, i ≤ j+min a 2 ∧ 0 < cuts 2 U i := by
  induction j generalizing U with
  | zero =>
    simpa using first_piece hu hn ha hp
  | succ j ih =>
    obtain ⟨ps,hfl,hl,ht⟩ := (positive_cuts 2 _ _ (by simp [hn])).mp hp
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      have hpf := (positive_fertility 2 p).mpr (ht p (by simp)).2
      have hpn := (ht p (by simp)).1
      rw [List.flatten_cons] at hfl
      rcases List.append_eq_append_iff.mp hfl with ⟨d,hU,hd⟩|⟨d,hp',hd⟩
      · by_cases hdn : d = []
        · rw [hdn,List.append_nil] at hU
          rw [hU]
          exact ⟨0,by omega,hpf⟩
        subst U
        have hdu := (Below.append.mp hu).2
        have hs : 0 < cuts 2 (d ++ List.replicate a x) j := by
          apply (positive_cuts 2 _ _ (by simp [hdn])).mpr
          exact ⟨ps,hd,Nat.succ.inj hl,fun y hy => ht y (List.mem_cons_of_mem _ hy)⟩
        obtain ⟨i,hi,hpos⟩ := ih hdu hdn hs
        exact ⟨i+1,by omega,(Nat.mul_pos hpf hpos).trans_le (concatenate _ _ hpn hdn)⟩
      · have hm : d = List.replicate d.length x := List.eq_replicate_of_mem fun y hy =>
          (List.mem_replicate.mp (hd.symm ▸ List.mem_append_left ps.flatten hy)).2
        have hs : d.length ≤ 3 := by
          have e := congrArg List.length hd
          rw [List.length_replicate,List.length_append] at e
          omega
        rw [hp',hm] at hpf
        obtain ⟨i,hi,hi'⟩ := first_piece hu hn hs hpf
        have e := congrArg List.length hd
        rw [List.length_replicate,List.length_append] at e
        exact ⟨i,by omega,hi'⟩

theorem fresh_sharp {U : Word} {x a t t' : Nat} (hu : Below x U) (hn : U ≠ [])
    (hi : a ≤ 3) (hc : First 2 U t) (hp : First 2 (U ++ List.replicate a x) t') :
    t ≤ t' + min a 2 := by
  obtain ⟨i,hi',hpos⟩ := fresh_positive hu hn hi hp.1
  exact Nat.le_trans (le_of_not_gt (fun h => hpos.ne' (hc.2 i h))) hi'

theorem fresh {U : Word} {x a t t' : Nat} (hu : Below x U) (hn : U ≠ [])
    (hlo : 1 ≤ a) (hi : a ≤ 3) (hc : First 2 U t)
    (hp : First 2 (U ++ List.replicate a x) t') : t ≤ t'+a := by
  have := fresh_sharp hu hn hi hc hp
  omega

end WordMiddle
#print axioms WordMiddle.two
#print axioms WordMiddle.fresh_sharp
#print axioms WordMiddle.fresh
