import WordTortoise

/-! Exact tortoise fibre counts via the last input maximum. No multiplicity
bound is used. The repeated-maximum formula includes the empty gap. -/
namespace WordTortoise
open GapSearch WordUpper WordFibres WordPositive WordSlots

variable {x : Nat} {P B : Word}

private theorem unique_last {A B C D : Word} (hb : Below x B) (hd : Below x D)
    (he : A ++ x::B = C ++ x::D) : A = C ∧ B = D := by
  have hr := congrArg List.reverse he
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at hr
  have hb' : Below x B.reverse := fun a h => hb a (List.mem_reverse.mp h)
  have hd' : Below x D.reverse := fun a h => hd a (List.mem_reverse.mp h)
  obtain ⟨e,f⟩ := unique hb' hd' hr
  exact ⟨List.reverse_inj.mp f,List.reverse_inj.mp e⟩

/-- Any finite set representing the weak split before the final output
maximum counts the exact fertility, provided the right input is strictly lower. -/
theorem last_fibre (hp : ∀ a ∈ P, a ≤ x) (s : Finset (Word × Word))
    (hs : ∀ A B, (A,B) ∈ s ↔ drain 1 [] A ++ drain 1 [] B = P ∧ Below x B) :
    fertility 1 (P ++ [x]) = s.card := by
  rw [← card_fibre,eq_comm]
  apply Finset.card_bij (fun a _ => a.1 ++ x :: a.2)
  · rintro ⟨A,B⟩ h
    obtain ⟨he,hb⟩ := (hs A B).mp h
    have ha : ∀ a ∈ A, a ≤ x := by
      intro a h
      apply hp
      rw [← he]
      exact List.mem_append_left _ ((conserves 1 A).mem_iff.mpr h)
    exact mem_fibre.mpr ((tortoise_last ha hb).trans (by rw [he]))
  · rintro ⟨A,B⟩ h ⟨C,D⟩ h' he
    obtain ⟨e,f⟩ := unique_last ((hs A B).mp h).2 ((hs C D).mp h').2 he
    exact Prod.ext e f
  · intro y hy
    have he := mem_fibre.mp hy
    have perm := (conserves 1 y).symm
    rw [he] at perm
    have hm : ∀ a ∈ y, a ≤ x := by
      intro a ha
      have h := perm.mem_iff.mp ha
      simp at h
      exact h.elim (hp a) (fun e => e.le)
    obtain ⟨A,B,rfl,hA,hB⟩ := split_last hm (perm.mem_iff.mpr (by simp))
    rw [tortoise_last hA hB] at he
    exact ⟨(A,B),(hs A B).mpr ⟨List.append_cancel_right he,hB⟩,rfl⟩

theorem fertility_lift (hp : Below x P) (hne : P ≠ []) :
    fertility 1 (P ++ [x]) = 2 * cuts 1 P 0 + cuts 1 P 1 := by
  rw [← card_slots2 1 P hne]
  apply last_fibre (fun a h => (hp a h).le)
  intro A B
  exact ⟨fun h => ⟨mem_slots2.mp h,(two hp h).2⟩,fun h => mem_slots2.mpr h.1⟩

theorem fertility_separated (hp : ∀ a ∈ P, a ≤ x) (hb : Below x B) :
    fertility 1 (P ++ [x] ++ B ++ [x]) = fertility 1 (P ++ [x]) * fertility 1 B := by
  have hm : ∀ a ∈ P ++ [x] ++ B, a ≤ x := by
    intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    exact ha.elim (fun h => h.elim (hp a) (fun e => e.le)) (fun h => (hb a h).le)
  rw [← card_fibre 1 (P ++ [x]),← card_fibre 1 B,← Finset.card_product]
  apply last_fibre hm
  intro A C
  rw [Finset.mem_product,mem_fibre,mem_fibre]
  constructor
  · rintro ⟨ha,hc⟩
    exact ⟨by rw [ha,hc],Below.input (m:=1) (by rw [hc]; exact hb)⟩
  · rintro ⟨he,hc⟩
    have hA : ∀ a ∈ drain 1 [] A, a ≤ x := by
      intro a h
      apply hm
      rw [← he]
      exact List.mem_append_left _ h
    have hx : x ∈ drain 1 [] A := by
      have h : x ∈ drain 1 [] A ++ drain 1 [] C := by rw [he]; simp
      exact (List.mem_append.mp h).resolve_right (hc.output 1).no
    obtain ⟨W,hw⟩ := ends hA hx ((positive_fertility _ _).mpr ⟨A,rfl⟩)
    rw [hw] at he ⊢
    simp only [List.append_assoc,List.singleton_append] at he
    obtain ⟨e,f⟩ := unique_last (hc.output 1) hb he
    exact ⟨by rw [e],f⟩

theorem fertility_pair (hp : Below x P) (hne : P ≠ []) :
    fertility 1 (P ++ [x,x]) = 2 * cuts 1 P 0 + cuts 1 P 1 := by
  have h := fertility_separated (fun a h => (hp a h).le) (B:=[]) (by simp [Below])
  simpa only [List.append_nil, List.append_assoc,List.singleton_append,
    fertility_lift hp hne,show fertility 1 [] = 1 by rfl,mul_one] using h

end WordTortoise

#print axioms WordTortoise.fertility_lift
#print axioms WordTortoise.fertility_separated
#print axioms WordTortoise.fertility_pair
