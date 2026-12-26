import WordUpperRuns

/-! Positive pieces for the tortoise. The last input maximum flushes the
entire stack, including all earlier copies of that maximum. -/
namespace WordTortoise
open GapSearch WordUpper WordFibres WordPositive

variable {x : Nat} {A B P w s : Word}

private theorem flush (hs : ∀ a ∈ s, a ≤ x) : feed 1 x s = (s,[x]) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha := hs a (by simp)
    have h : a < x ∨ a = x := by omega
    have hs' : ∀ b ∈ s, b ≤ x := fun b hb => hs b (by simp [hb])
    simp [feed,h,ih hs']

private theorem drain_last (hs : ∀ a ∈ s, a ≤ x) (ha : ∀ a ∈ A, a ≤ x)
    (hb : Below x B) :
    drain 1 s (A ++ x :: B) = drain 1 s A ++ drain 1 [] B ++ [x] := by
  induction A generalizing s with
  | nil =>
    simp only [List.nil_append,drain,flush hs,finish 1 hb (t:=[x]) (by simp),
      List.append_assoc]
  | cons a A ih =>
    have ha' : ∀ b ∈ A, b ≤ x := fun b h => ha b (by simp [h])
    have hf : ∀ b ∈ (feed 1 a s).2, b ≤ x := by
      intro b h
      have hm := (feed_perm 1 a s).mem_iff.mp (List.mem_append_right _ h)
      rcases List.mem_cons.mp hm with rfl|h'
      · exact ha _ (by simp)
      · exact hs b h'
    simp only [List.cons_append,drain,ih hf ha',List.append_assoc]

theorem tortoise_last (ha : ∀ a ∈ A, a ≤ x) (hb : Below x B) :
    drain 1 [] (A ++ x :: B) = drain 1 [] A ++ drain 1 [] B ++ [x] :=
  drain_last (by simp) ha hb

theorem split_last (hm : ∀ a ∈ w, a ≤ x) (hx : x ∈ w) :
    ∃ A B : Word, w = A ++ x :: B ∧ (∀ a ∈ A, a ≤ x) ∧ Below x B := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    have hw : ∀ b ∈ w, b ≤ x := fun b hb => hm b (by simp [hb])
    by_cases h : x ∈ w
    · obtain ⟨A,B,rfl,hA,hB⟩ := ih hw h
      refine ⟨a::A,B,rfl,?_,hB⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb'
      · exact hm _ (by simp)
      · exact hA _ hb'
    have he : x = a := (List.mem_cons.mp hx).resolve_right h
    subst a
    refine ⟨[],w,rfl,by simp,?_⟩
    intro b hb
    have := hw b hb
    have hne : b ≠ x := by rintro rfl; exact h hb
    omega

/-- The last maximum splits a positive tortoise word into attainable pieces,
the second strictly below the maximum. Both can initially be empty. -/
theorem positive_split (hp : ∀ a ∈ P, a ≤ x) (hf : 0 < fertility 1 (P ++ [x])) :
    ∃ A B : Word, P = A ++ B ∧ Below x B ∧
      0 < fertility 1 A ∧ 0 < fertility 1 B := by
  obtain ⟨y,hy⟩ := (positive_fertility 1 _).mp hf
  have perm := (conserves 1 y).symm
  rw [hy] at perm
  have hm : ∀ a ∈ y, a ≤ x := by
    intro a ha
    have h := perm.mem_iff.mp ha
    simp at h
    exact h.elim (hp a) (fun e => e.le)
  obtain ⟨A,B,rfl,hA,hB⟩ := split_last hm (perm.mem_iff.mpr (by simp))
  rw [tortoise_last hA hB] at hy
  exact ⟨_,_,List.append_cancel_right hy.symm,hB.output 1,
    (positive_fertility _ _).mpr ⟨A,rfl⟩,(positive_fertility _ _).mpr ⟨B,rfl⟩⟩

theorem ends (hm : ∀ a ∈ w, a ≤ x) (hx : x ∈ w) (hf : 0 < fertility 1 w) :
    ∃ u : Word, w = u ++ [x] := by
  obtain ⟨y,rfl⟩ := (positive_fertility 1 _).mp hf
  have perm := conserves 1 y
  obtain ⟨A,B,rfl,hA,hB⟩ := split_last (x:=x) (w:=y)
    (fun a h => hm a (perm.mem_iff.mpr h)) (perm.mem_iff.mp hx)
  exact ⟨_,tortoise_last hA hB⟩

theorem positive_separated (hp : ∀ a ∈ P, a ≤ x) (hb : Below x B)
    (hf : 0 < fertility 1 (P ++ [x] ++ B ++ [x])) :
    0 < fertility 1 (P ++ [x]) ∧ 0 < fertility 1 B := by
  have hm : ∀ a ∈ P ++ [x] ++ B, a ≤ x := by
    intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    exact ha.elim (fun h => h.elim (hp a) (fun e => e.le)) (fun h => (hb a h).le)
  obtain ⟨U,V,he,hV,hu,hv⟩ := positive_split hm hf
  have hx : x ∈ U := by
    have h : x ∈ U ++ V := by rw [← he]; simp
    exact (List.mem_append.mp h).resolve_right hV.no
  obtain ⟨W,rfl⟩ := ends (fun a h => hm a (he.symm ▸ List.mem_append_left V h)) hx hu
  have hr := congrArg List.reverse he
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at hr
  have hbr : Below x B.reverse := fun a h => hb a (List.mem_reverse.mp h)
  have hvr : Below x V.reverse := fun a h => hV a (List.mem_reverse.mp h)
  obtain ⟨hv',hw'⟩ := unique hbr hvr hr
  have e1 : B = V := List.reverse_inj.mp hv'
  have e2 : P = W := List.reverse_inj.mp hw'
  rw [e1,e2]
  exact ⟨hu,hv⟩

theorem positive_lift (hp : Below x P) (hne : P ≠ []) (hf : 0 < fertility 1 (P ++ [x])) :
    0 < cuts 1 P 0 ∨ 0 < cuts 1 P 1 := by
  obtain ⟨A,B,he,_,ha,hb⟩ := positive_split (fun a h => (hp a h).le) hf
  by_cases ea : A = []
  · rw [ea,List.nil_append] at he
    exact Or.inl (by rw [he,cuts]; exact hb)
  by_cases eb : B = []
  · rw [eb,List.append_nil] at he
    exact Or.inl (by rw [he,cuts]; exact ha)
  right
  apply (positive_cuts 1 1 P hne).mpr
  refine ⟨[A,B],by simp [he],rfl,?_⟩
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨ea,(positive_fertility _ _).mp ha⟩
  · exact ⟨eb,(positive_fertility _ _).mp hb⟩

end WordTortoise

#print axioms WordTortoise.positive_separated
#print axioms WordTortoise.positive_lift
