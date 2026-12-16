import Joint.Reduction

/-! Both maps are closed under unions of overlapping positive intervals. -/
namespace Quarter.Upper
open Fertility Joint List
variable {s : Fertility.Mode} {a b c i w : Word} {x m : Nat}

private theorem node (p : 0 < score s a) (q : 0 < score s b)
    (l : Below a (leftBound s x)) (r : Below b (rightBound s x)) :
    0 < score s (a ++ b ++ [x]) := by
  obtain ⟨_,p⟩ := positive.mp p
  obtain ⟨_,q⟩ := positive.mp q
  exact positive.mpr ⟨_,Pass.node p q l r⟩

theorem last_bound (p : 0 < score s (a ++ [x])) (hx : x < m) :
    Below (a ++ [x]) m := by
  obtain ⟨_,h⟩ := positive.mp p
  obtain ⟨_,_,u,v,_,rfl,_,_,l,r⟩ := invert h
  exact below_append.mpr ⟨below_append.mpr ⟨below_mono l (by cases s <;> simp [leftBound] <;> omega),
      below_mono r (by cases s <;> simp [rightBound] <;> omega)⟩,by simpa [Below]⟩

private theorem extend (p : 0 < score s (a ++ b)) (nb : b ≠ []) (h : Below b m) :
    Below a m := by
  obtain rfl | ⟨y,c,e⟩ := eq_nil_or_concat b
  · contradiction
  rw [concat_eq_append] at e
  subst b
  rw [← append_assoc] at p
  exact (below_append.mp (below_append.mp (last_bound p (h c (by simp)))).1).1

private theorem merge (p : Pass s i w) (e : w = b ++ c)
    (q : 0 < score s (a ++ b)) (nb : b ≠ []) : 0 < score s (a ++ w) := by
  induction p generalizing a b c with
  | nil => simp at e; exact (nb e.1).elim
  | @node i j l r m p₁ p₂ h₁ h₂ ih₁ ih₂ =>
    obtain rfl | ⟨z,y,hz⟩ := eq_nil_or_concat c
    · rw [e,append_nil]; exact q
    rw [concat_eq_append] at hz
    subst c
    rw [← append_assoc b] at e
    have ee := (append_inj' e rfl).1
    rcases append_eq_append_iff.mp ee.symm with ⟨u,eb,_⟩ | ⟨u,eb,er⟩
    · have hb := (below_append.mp (eb ▸ h₁ : Below (b ++ u) _)).1
      rw [← append_assoc,← append_assoc]
      exact node (ih₁ eb q nb) (positive.mpr ⟨_,p₂⟩)
        (below_append.mpr ⟨extend q nb hb,h₁⟩) h₂
    · by_cases hu : u = []
      · subst u
        simp at eb
        subst b
        rw [← append_assoc,← append_assoc]
        exact node q (positive.mpr ⟨_,p₂⟩) (below_append.mpr ⟨extend q nb h₁,h₁⟩) h₂
      have pu : 0 < score s ((a ++ l) ++ u) := by simpa [eb] using q
      have hb := (below_append.mp (er ▸ h₂ : Below (u ++ z) _)).1
      rw [← append_assoc,← append_assoc]
      simpa using (node (a:=[]) (x:=m) (by simp [empty]) (ih₂ er pu hu) (by simp [Below])
        (below_append.mpr ⟨extend pu hu hb,h₂⟩))

theorem overlap (p : 0 < score s (a ++ b)) (q : 0 < score s (b ++ c)) (nb : b ≠ []) :
    0 < score s (a ++ b ++ c) := by
  obtain ⟨_,h⟩ := positive.mp q
  rw [append_assoc]
  exact merge h rfl p nb

theorem descend (pa : 0 < score s a) (pb : 0 < score s b) (neg : score s (a++b)=0) :
    Joint.edge a b = -1 := by
  obtain rfl | ⟨t,y,e⟩ := eq_nil_or_concat a
  · simp at neg; omega
  rw [concat_eq_append] at e
  subst a
  have nb : b ≠ [] := by intro e; subst b; simp at neg; omega
  obtain ⟨x,u,rfl⟩ := exists_cons_of_ne_nil nb
  have hx : x < y := by
    apply Classical.byContradiction
    intro h
    have hh := last_bound pa (show y < x+1 by omega)
    have pp : 0 < score s (t ++ [y] ++ [x]) := by
      cases s with
      | hare =>
        simpa using node (a:=[]) (x:=x) (by simp [empty]) pa (by simp [Below]) hh
      | tortoise =>
        simpa using node (b:=[]) (x:=x) pa (by simp [empty]) hh (by simp [Below])
    have := overlap (c:=u) pp pb (by simp)
    rw [append_assoc, singleton_append, neg] at this
    omega
  rw [edge_pair]
  simp [cmp,hx,Nat.not_lt_of_ge (Nat.le_of_lt hx)]

end Quarter.Upper
