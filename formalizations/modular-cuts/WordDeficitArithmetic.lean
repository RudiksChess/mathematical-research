import WordPrime

/-! Accounting for all retained entries. These inequalities use only orders,
leading coefficients and gap data. They never evaluate a polynomial. -/

namespace WordDeficit
open GapSearch GapSchedule GapBudget EndpointUpper

def Good (h t v m : Nat) : Prop :=
  ∃ gs : List Gap, Valid Retained Ω h t v gs ∧ v ≤ m + 2*gs.length

variable {h p t v m i s u q l j k b : Nat}

theorem base (hh : 0 < h) : Good h t 0 m :=
  ⟨[],⟨hh,by simp,Nat.one_dvd _,Nat.zero_le _⟩,Nat.zero_le _⟩

theorem fresh (hc : Good h i u l) (hv : v+b=u)
    (ht : i ≤ t+1) (hm : l ≤ m+b) (hb : 1 ≤ b) : Good h t v m := by
  obtain ⟨gs,hg,hl⟩ := hc
  have := hg.budget
  exact ⟨gs,⟨hg.pos,hg.all,hg.divides,by omega⟩,by omega⟩

theorem combine (hl : Good h i u l) (hj : Good p s q j)
    (cost_le : v+i+s ≤ t+u+q) (ord_le : v+l+j ≤ m+u+q) :
    Good (h*p) t v m := by
  obtain ⟨ys,hy,ey⟩ := hl
  obtain ⟨zs,hz,ez⟩ := hj
  refine ⟨ys++zs,⟨Nat.mul_pos hy.pos hz.pos,?_,?_,?_⟩,?_⟩
  · exact fun g hg => (List.mem_append.mp hg).elim (hy.all g) (hz.all g)
  · rw [product_append]
    exact Nat.mul_dvd_mul hy.divides hz.divides
  · rw [cost_append,factors.mul _ _ hy.pos hz.pos]
    have := hy.budget
    have := hz.budget
    omega
  · rw [List.length_append]
    omega

theorem short (hp : 2 ≤ p) (hl : Good h i u l) (hs : i+s ≤ t)
    (hm : l ≤ m+1) (hc : l+1 ≤ m ∨ (3 ≤ p ∧ Retained (p,s))) :
    Good (h*p) t (u+1) m := by
  obtain ⟨gs,hg,he⟩ := hl
  have hp' := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp
  have hpos := Nat.mul_pos hg.pos hp'
  have := hg.budget
  have := factors.pos _ hp
  rcases hc with hy|⟨h3,hr⟩
  · refine ⟨gs,⟨hpos,hg.all,Nat.dvd_mul_right_of_dvd hg.divides _,?_⟩,by omega⟩
    rw [factors.mul _ _ hg.pos hp']
    omega
  · refine ⟨(p,s)::gs,⟨hpos,?_,?_,?_⟩,?_⟩
    · intro g h
      rcases List.mem_cons.mp h with rfl|hm
      · exact ⟨h3,hr⟩
      · exact hg.all _ hm
    · rw [product,Nat.mul_comm h p]
      exact Nat.mul_dvd_mul_left _ hg.divides
    · rw [cost,factors.mul _ _ hg.pos hp']
      dsimp only
      omega
    · rw [List.length_cons]
      omega

theorem prefix_bound (hG : Good h 1 3 m) : 3 ≤ m+2*optimum h := by
  obtain ⟨gs,hg,he⟩ := hG
  have := hg.budget
  have hf : Feasible Retained Ω h gs := ⟨hg.all,hg.divides,by omega⟩
  have := (optimum_spec hg.pos).2 gs hf
  omega

end WordDeficit
#print axioms WordDeficit.combine
#print axioms WordDeficit.short
#print axioms WordDeficit.prefix_bound
