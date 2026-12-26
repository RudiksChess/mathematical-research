import WordUpperLift

/-! Exhaustive decomposition by terminal maxima. The equality a=0 in the
second case means a forced split with no returning maximum. -/

namespace WordPrime
open GapSearch WordUpper

inductive Shape : Word → Prop where
  | lift {x a : Nat} {U : Word}
      (hu : Below x U) (hlo : 1 ≤ a) (hi : a ≤ 3) :
      Shape (U ++ List.replicate a x)
  | gap {x b : Nat} {A B : Word}
      (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B) (hi : b ≤ 2) :
      Shape (A ++ [x] ++ (B ++ List.replicate b x))

private theorem peel (w : Word) (x : Nat) :
    ∃ (b : Nat) (r : Word), w = List.replicate b x ++ r ∧ ∀ s : Word, r ≠ x::s := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases he : a=x
    · subst a
      obtain ⟨b,r,eq,h⟩ := ih
      exact ⟨b+1,r,by rw [eq,List.replicate_succ,List.cons_append],h⟩
    · exact ⟨0,a::w,rfl,by simp [he]⟩

theorem shape (w : Word) (hn : w ≠ []) (hc : Bounded w) : Shape w := by
  let x := w.max hn
  have hm : ∀ a ∈ w, a ≤ x := fun _ ha => List.le_max_of_mem ha
  have hx : 0 < w.count x := List.count_pos_iff.mpr (List.max_mem hn)
  obtain ⟨b,r,e,hr⟩ := peel w.reverse x
  have he := congrArg List.reverse e
  rw [List.reverse_reverse,List.reverse_append,List.reverse_replicate] at he
  have hm' : ∀ a ∈ r, a ≤ x := by
    intro a ha
    apply hm
    rw [he]
    exact List.mem_append_left _ (List.mem_reverse.mpr ha)
  have hc' := hc x
  rw [he,List.count_append,List.count_reverse,List.count_replicate_self] at hx hc'
  by_cases h : r.count x = 0
  · rw [he]
    refine Shape.lift ?_ (by omega) (by omega)
    intro a ha
    have ha' := List.mem_reverse.mp ha
    have := hm' a ha'
    have hne : a ≠ x := by intro hh; rw [hh] at ha'; exact List.count_eq_zero.mp h ha'
    omega
  obtain ⟨B,A,eq,hl,ha,_⟩ := split_first (n:=r.count x-1) hm' (by omega)
  have hb : B ≠ [] := by
    intro hz
    rw [hz,List.nil_append] at eq
    exact hr _ eq
  rw [he,eq,List.reverse_append,List.reverse_cons,List.append_assoc (A.reverse ++ [x])]
  exact Shape.gap (fun a h => ha a (List.mem_reverse.mp h))
    (fun he => hb (List.reverse_eq_nil_iff.mp he))
    (fun a h => hl a (List.mem_reverse.mp h)) (by omega)

end WordPrime
#print axioms WordPrime.shape
