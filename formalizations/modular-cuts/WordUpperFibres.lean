import WordUpperDrain
import WordSlots

/-! Actual terminal fibres. The number of occupied weak slots is 4, 3 or 2
before allowing empty words. Surjectivity follows by splitting at maxima. -/

namespace WordUpper
open GapSearch WordFibres WordSlots

variable {A B C D P Q R S w : Word} {m x : Nat}

theorem Below.input (h : Below x (drain m [] w)) : Below x w :=
  fun b hb => h b ((conserves m w).mem_iff.mpr hb)

theorem unique {A P : Word} (ha : Below x A) (hp : Below x P)
    (he : A ++ x::B = P ++ x::Q) : A=P ∧ B=Q := by
  induction A generalizing P with
  | nil =>
    cases P with
    | nil => simpa using he
    | cons p ps =>
      have := hp p (by simp)
      simp at he
      omega
  | cons a as ih =>
    cases P with
    | nil =>
      have := ha a (by simp)
      simp at he
      omega
    | cons p ps =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨he',he''⟩ := ih (fun b hb => ha b (by simp [hb]))
        (fun b hb => hp b (by simp [hb])) he.2
      exact ⟨by rw [he.1,he'], he''⟩

private theorem join_inj (ha : Below x A) (hb : Below x B) (hc : Below x C)
    (hp : Below x P) (hq : Below x Q) (hr : Below x R)
    (he : join4 x A B C D = join4 x P Q R S) : A=P ∧ B=Q ∧ C=R ∧ D=S := by
  obtain ⟨e,e'⟩ := unique ha hp he
  obtain ⟨f,f'⟩ := unique hb hq e'
  exact ⟨e,f,unique hc hr f'⟩

theorem split_fibre (hw : Below x w) (h : P ∈ fibre m (w ++ [x,x,x])) :
    ∃ A B C D : Word, P = join4 x A B C D ∧ Below x A ∧ Below x B ∧ Below x C ∧ Below x D := by
  have hperm := (conserves m P).symm
  rw [mem_fibre.mp h] at hperm
  apply split_four
  · intro a ha
    have he := hperm.mem_iff.mp ha
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at he
    exact he.elim (fun hm => (hw a hm).le) (fun e => e.le)
  · rw [hperm.count_eq,List.count_append,List.count_eq_zero.mpr hw.no]
    simp

private theorem four (hw : Below x w) (h : (A,B,C,D) ∈ slots4 m w) :
    Below x A ∧ Below x B ∧ Below x C ∧ Below x D := by
  rw [← mem_slots4.mp h] at hw
  simp only [Below.append] at hw
  exact ⟨hw.1.1.1.input,hw.1.1.2.input,hw.1.2.input,hw.2.input⟩

theorem hare_fibre (hw : Below x w) :
    fertility 3 (w ++ [x,x,x]) = (slots4 3 w).card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => join4 x a.1 a.2.1 a.2.2.1 a.2.2.2)
  · rintro ⟨a,b,c,d⟩ h
    obtain ⟨ha,hb,hc,hd⟩ := four hw h
    exact mem_fibre.mpr ((hare ha hb hc hd).trans (by rw [mem_slots4.mp h]))
  · rintro ⟨a,b,c,d⟩ h ⟨p,q,r,s⟩ h' he
    obtain ⟨ha,hb,hc,_⟩ := four hw h
    obtain ⟨hp,hq,hr,_⟩ := four hw h'
    simpa only [Prod.mk.injEq] using join_inj ha hb hc hp hq hr he
  · intro P h
    obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := split_fibre hw h
    have he := mem_fibre.mp h
    rw [hare ha hb hc hd] at he
    exact ⟨(a,b,c,d),mem_slots4.mpr (List.append_cancel_right he),rfl⟩


theorem three (hw : Below x w) (h : (A,B,C) ∈ slots3 m w) :
    Below x A ∧ Below x B ∧ Below x C := by
  rw [← mem_slots3.mp h] at hw
  simp only [Below.append] at hw
  exact ⟨hw.1.1.input,hw.1.2.input,hw.2.input⟩

theorem two (hw : Below x w) (h : (A,B) ∈ slots2 m w) :
    Below x A ∧ Below x B := by
  rw [← mem_slots2.mp h] at hw
  simp only [Below.append] at hw
  exact ⟨hw.1.input,hw.2.input⟩

private theorem empty_input (h : drain m [] A = []) : A = [] := by
  have he := (conserves m A).length_eq
  rw [h] at he
  exact List.length_eq_zero_iff.mp he.symm

theorem middle_fibre (hw : Below x w) :
    fertility 2 (w ++ [x,x,x]) = (slots3 2 w).card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => join4 x a.1 a.2.1 a.2.2 [])
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc⟩ := three hw h
    exact mem_fibre.mpr ((middle ha hb hc (D:=[]) (by simp [Below])).trans
      (by rw [mem_slots3.mp h]; rfl))
  · rintro ⟨a,b,c⟩ h ⟨p,q,r⟩ h' he
    obtain ⟨ha,hb,hc⟩ := three hw h
    obtain ⟨hp,hq,hr⟩ := three hw h'
    obtain ⟨e,f,g,_⟩ := join_inj ha hb hc hp hq hr he
    rw [e,f,g]
  · intro P h
    obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := split_fibre hw h
    have he := mem_fibre.mp h
    rw [middle ha hb hc hd] at he
    have hpre := Below.append.mpr ⟨Below.append.mpr ⟨ha.output 2,hb.output 2⟩,hc.output 2⟩
    obtain ⟨e,f⟩ := unique hpre hw he
    have ed := empty_input (A:=d) (m:=2) (List.append_cancel_right (bs:=[x,x]) f)
    exact ⟨(a,b,c),mem_slots3.mpr e,by rw [ed]⟩

theorem tortoise_fibre (hw : Below x w) :
    fertility 1 (w ++ [x,x,x]) = (slots2 1 w).card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => join4 x a.1 a.2 [] [])
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := two hw h
    exact mem_fibre.mpr ((tortoise ha hb (C:=[]) (D:=[]) (by simp [Below]) (by simp [Below])).trans
      (by rw [mem_slots2.mp h]; rfl))
  · rintro ⟨a,b⟩ h ⟨p,q⟩ h' he
    obtain ⟨ha,hb⟩ := two hw h
    obtain ⟨hp,hq⟩ := two hw h'
    have hz : Below x [] := by simp [Below]
    obtain ⟨e,f,_⟩ := join_inj ha hb hz hp hq hz he
    rw [e,f]
  · intro P h
    obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := split_fibre hw h
    have he := mem_fibre.mp h
    rw [tortoise ha hb hc hd] at he
    obtain ⟨e,f⟩ := unique (Below.append.mpr ⟨ha.output 1,hb.output 1⟩) hw he
    obtain ⟨g,i⟩ := unique (P:=[]) (Q:=[x]) (hc.output 1) (by simp [Below]) f
    have ed := empty_input (A:=d) (m:=1) (List.append_cancel_right (bs:=[x]) i)
    exact ⟨(a,b),mem_slots2.mpr e,by rw [empty_input g,ed]⟩

end WordUpper
#print axioms WordUpper.hare_fibre
#print axioms WordUpper.middle_fibre
#print axioms WordUpper.tortoise_fibre
