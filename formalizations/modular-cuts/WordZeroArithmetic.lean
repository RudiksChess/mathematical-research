import WordPrime

/-! A single affordable retained gap suffices to rule out a positive
order deficit when the optimum is zero. Costs use a subtraction-free
form of the available budget. -/
namespace WordZero
open GapSearch GapSchedule GapBudget

def Affordable (h t v : Nat) : Prop :=
  ∃ g : Gap, 3 ≤ g.1 ∧ Retained g ∧ g.1 ∣ h ∧ (Ω g.1 + g.2 - 1) + v ≤ Ω h + t

def Good (h t v m : Nat) := m < v → Affordable h t v

variable {h p t v m i s u q l j k b : Nat}

theorem Affordable.transport {a : Nat} (ha : Affordable a i u) (hd : a ∣ h)
    (he : Ω a + i + v ≤ Ω h + t + u) : Affordable h t v := by
  obtain ⟨g,hg,hr,hw,hb⟩ := ha
  exact ⟨g,hg,hr,dvd_trans hw hd,by omega⟩

theorem Affordable.positive (ha : Affordable h 1 3) (hh : 0 < h) : 0 < optimum h := by
  obtain ⟨g,hg,hr,hd,hc⟩ := ha
  exact (one_gap hh).mpr ⟨g,hg,hr,hd,by omega⟩

theorem fresh (hc : Good h i u l) (hv : v+b=u)
    (ht : i ≤ t+1) (hm : l ≤ m+b) (hb : 1 ≤ b) : Good h t v m := by
  intro h
  exact (hc (by omega)).transport (dvd_refl _) (by omega)

theorem forced (hh : 0 < h) (hp : 0 < p) (ha : u ≤ Ω h+i) (hb : q ≤ Ω p+s)
    (hl : Good h i u l) (hj : Good p s q j) :
    Good (h*p) (i+s+1) (u+q+1) (l+j+1) := by
  intro e
  have := factors.mul h p hh hp
  by_cases he : l < u
  · exact (hl he).transport (dvd_mul_right _ _) (by omega)
  · exact (hj (by omega)).transport (dvd_mul_left _ _) (by omega)

theorem full (hh : 0 < h) (hp : 0 < p) (ha : u ≤ Ω h+i) (hg : q ≤ Ω p+s)
    (hl : Good h i u l) (hj : Good p s q j)
    (hs : i+s ≤ t) (hb : 1 ≤ b) (he : k+b=q) (hm : l+j+1 ≤ m+b) :
    Good (h*p) t (u+k+1) m := by
  intro e
  have := factors.mul h p hh hp
  by_cases hy : l < u
  · exact (hl hy).transport (dvd_mul_right _ _) (by omega)
  · exact (hj (by omega)).transport (dvd_mul_left _ _) (by omega)

theorem short (hh : 0 < h) (hp : 2 ≤ p) (ha : u ≤ Ω h+i)
    (hl : Good h i u l) (hs : i+s ≤ t)
    (hc : l+1 ≤ m ∨ (3 ≤ p ∧ Retained (p,s))) :
    Good (h*p) t (u+1) m := by
  intro e
  have := factors.mul h p hh (by omega)
  have := factors.pos p hp
  rcases hc with he|⟨h3,hr⟩
  · exact (hl (by omega)).transport (dvd_mul_right _ _) (by omega)
  · refine ⟨(p,s),h3,hr,dvd_mul_left _ _,?_⟩
    dsimp only
    omega

end WordZero
#print axioms WordZero.Affordable.positive
#print axioms WordZero.forced
#print axioms WordZero.full
#print axioms WordZero.short
