import WordPositive

/-! The effect of a maximal-letter barrier on the executable stack.
No positivity assumptions are imposed on intermediate stack words. -/
namespace WordUpper
open GapSearch WordFibres WordPositive

def Below (x : Nat) (w : Word) := ∀ a ∈ w, a < x

variable {x a m : Nat} {s w t : Word}

theorem Below.output (h : Below x w) (m : Nat) : Below x (drain m [] w) :=
  fun b hb => h b ((conserves m w).mem_iff.mp hb)

theorem Below.no (h : Below x w) : x ∉ w := fun hx => Nat.lt_irrefl x (h x hx)

theorem Below.append : Below x (s ++ w) ↔ Below x s ∧ Below x w := by
  simp [Below, or_imp, forall_and]

private theorem test_barrier (ha : a < x) (ht : ∀ b ∈ t, b=x) (k : Nat) (bs : Word) :
    ((List.take k (bs ++ t)).length = k ∧ (List.take k (bs ++ t)).all (· == a)) ↔
    ((bs.take k).length = k ∧ (bs.take k).all (· == a)) := by
  by_cases hk : k ≤ bs.length
  · rw [List.take_append_of_le_length hk]
  rw [List.take_append]
  have hb : (bs.take k).length < k := by rw [List.length_take]; omega
  constructor
  · rintro ⟨hl,hall⟩
    rw [List.length_append] at hl
    have hn : t.take (k-bs.length) ≠ [] := by
      intro he
      rw [he,List.length_nil] at hl
      omega
    obtain ⟨b,hb'⟩ := List.exists_mem_of_ne_nil _ hn
    have hm := ht b (List.mem_of_mem_take hb')
    have he := List.all_eq_true.mp hall b (List.mem_append_right _ hb')
    simp only [beq_iff_eq] at he
    omega
  · intro h
    have := h.1
    omega

theorem feed_barrier (m : Nat) (s : Word) (ha : a < x) (ht : ∀ b ∈ t, b=x) :
    feed m a (s ++ t) = ((feed m a s).1, (feed m a s).2 ++ t) := by
  induction s with
  | nil =>
    cases t with
    | nil => rfl
    | cons b bs =>
      have hb := ht b (by simp)
      simp [feed,hb, Nat.not_lt.mpr ha.le, Nat.ne_of_gt ha]
  | cons b bs ih =>
    simp only [List.cons_append,feed,test_barrier ha ht,ih]
    split <;> rfl

theorem feed_flush (m : Nat) (t : Word) (hs : Below x s) :
    feed m x (s ++ t) = (s ++ (feed m x t).1, (feed m x t).2) := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    have hb := hs b (by simp)
    have hbs : Below x bs := fun a ha => hs a (by simp [ha])
    simp [feed,hb,ih hbs]

theorem drain_barrier (m : Nat) (s : Word) (hw : Below x w) (ht : ∀ b ∈ t, b=x) :
    drain m (s++t) w = drain m s w ++ t := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have ha := hw a (by simp)
    have hw' : Below x w := fun b hb => hw b (by simp [hb])
    simp only [drain, feed_barrier m s ha ht, ih _ hw', List.append_assoc]

theorem drain_flush (m : Nat) (r : Word) (hs : Below x s) (hw : Below x w)
    (ht : ∀ b ∈ t, b=x) :
    drain m (s++t) (w ++ x::r) =
    drain m s w ++ ((feed m x t).1 ++ drain m (feed m x t).2 r) := by
  induction w generalizing s with
  | nil => simp only [List.nil_append,drain,feed_flush m t hs,List.append_assoc]
  | cons a w ih =>
    have ha := hw a (by simp)
    have hw' : Below x w := fun b hb => hw b (by simp [hb])
    have hs' : Below x (feed m a s).2 := by
      intro b hb
      have := (feed_perm m a s).mem_iff.mp (List.mem_append_right _ hb)
      rcases List.mem_cons.mp this with rfl|h
      · exact ha
      · exact hs _ h
    simp only [List.cons_append,drain, feed_barrier m s ha ht, ih hs' hw', List.append_assoc]

theorem step (m : Nat) (r : Word) (hw : Below x w) (ht : ∀ b ∈ t, b=x) :
    drain m t (w ++ x::r) =
    drain m [] w ++ ((feed m x t).1 ++ drain m (feed m x t).2 r) :=
  drain_flush (s:=[]) m r (by simp [Below]) hw ht

theorem finish (m : Nat) (hw : Below x w) (ht : ∀ b ∈ t, b=x) :
    drain m t w = drain m [] w ++ t :=
  drain_barrier m [] hw ht

def join4 (x : Nat) (A B C D : Word) := A ++ x :: (B ++ x :: (C ++ x :: D))

variable {A B C D : Word}

theorem hare (ha : Below x A) (hb : Below x B) (hc : Below x C) (hd : Below x D) :
    drain 3 [] (join4 x A B C D) =
    drain 3 [] A ++ drain 3 [] B ++ drain 3 [] C ++ drain 3 [] D ++ [x,x,x] := by
  unfold join4
  rw [step 3 _ ha (by simp), show feed 3 x [] = ([],[x]) by rfl]
  simp only [List.nil_append]
  rw [step 3 _ hb (by simp), show feed 3 x [x] = ([],[x,x]) by simp [feed]]
  simp only [List.nil_append]
  rw [step 3 _ hc (by simp), show feed 3 x [x,x] = ([],[x,x,x]) by simp [feed]]
  simp only [List.nil_append,finish 3 hd (t:=[x,x,x]) (by simp),List.append_assoc]


theorem middle (ha : Below x A) (hb : Below x B) (hc : Below x C) (hd : Below x D) :
    drain 2 [] (join4 x A B C D) =
    drain 2 [] A ++ drain 2 [] B ++ drain 2 [] C ++ x :: (drain 2 [] D ++ [x,x]) := by
  unfold join4
  rw [step 2 _ ha (by simp), show feed 2 x [] = ([],[x]) by rfl]
  simp only [List.nil_append]
  rw [step 2 _ hb (by simp), show feed 2 x [x] = ([],[x,x]) by simp [feed]]
  simp only [List.nil_append]
  rw [step 2 _ hc (by simp), show feed 2 x [x,x] = ([x],[x,x]) by simp [feed]]
  simp only [List.singleton_append,finish 2 hd (t:=[x,x]) (by simp),List.append_assoc]

theorem tortoise (ha : Below x A) (hb : Below x B) (hc : Below x C) (hd : Below x D) :
    drain 1 [] (join4 x A B C D) =
    drain 1 [] A ++ drain 1 [] B ++ x :: (drain 1 [] C ++ x :: (drain 1 [] D ++ [x])) := by
  unfold join4
  rw [step 1 _ ha (by simp), show feed 1 x [] = ([],[x]) by rfl]
  simp only [List.nil_append]
  rw [step 1 _ hb (by simp), show feed 1 x [x] = ([x],[x]) by simp [feed]]
  simp only [List.singleton_append]
  rw [step 1 _ hc (by simp), show feed 1 x [x] = ([x],[x]) by simp [feed]]
  simp only [List.singleton_append,finish 1 hd (t:=[x]) (by simp),List.append_assoc]

theorem split_first {n : Nat} (hm : ∀ a ∈ w, a ≤ x) (hn : w.count x = n+1) :
    ∃ A B : Word, w = A ++ x :: B ∧ Below x A ∧ (∀ a ∈ B, a ≤ x) ∧ B.count x = n := by
  induction w with
  | nil => simp at hn
  | cons a w ih =>
    have ha := hm a (by simp)
    have hw : ∀ b ∈ w, b ≤ x := fun b hb => hm b (by simp [hb])
    by_cases he : a = x
    · subst a
      exact ⟨[],w,rfl,by simp [Below],hw,by simpa using hn⟩
    simp [he] at hn
    obtain ⟨A,B,rfl,hA,hB,h⟩ := ih hw hn
    refine ⟨a::A,B,rfl,?_,hB,h⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · omega
    · exact hA b h'

theorem split_four (hm : ∀ a ∈ w, a ≤ x) (hn : w.count x = 3) :
    ∃ A B C D : Word, w = join4 x A B C D ∧ Below x A ∧ Below x B ∧ Below x C ∧ Below x D := by
  obtain ⟨A,R,rfl,ha,hR,hr⟩ := split_first (n:=2) hm hn
  obtain ⟨B,S,rfl,hb,hS,hs⟩ := split_first (n:=1) hR hr
  obtain ⟨C,D,rfl,hc,hD,hd⟩ := split_first (n:=0) hS hs
  refine ⟨A,B,C,D,rfl,ha,hb,hc,?_⟩
  intro a hmD
  have := hD a hmD
  have he : a ≠ x := by rintro rfl; exact List.count_eq_zero.mp hd hmD
  omega

theorem positive_hare (hm : ∀ a ∈ w, a ≤ x) (hn : w.count x = 3)
    (hf : 0 < fertility 3 w) : ∃ U : Word, w = U ++ [x,x,x] ∧ Below x U := by
  obtain ⟨y,rfl⟩ := (positive_fertility 3 w).mp hf
  have hy := conserves 3 y
  obtain ⟨A,B,C,D,rfl,ha,hb,hc,hd⟩ := split_four
    (fun a h => hm a (hy.mem_iff.mpr h)) ((hy.count_eq x).symm.trans hn)
  exact ⟨_,hare ha hb hc hd,by simp only [Below.append]; exact
    ⟨⟨⟨ha.output _,hb.output _⟩,hc.output _⟩,hd.output _⟩⟩

end WordUpper
#print axioms WordUpper.positive_hare
#print axioms WordUpper.middle
#print axioms WordUpper.tortoise
