import Std

/-!
# Two-coefficient exclusions for the middle spectra at six and nine

This models an overestimate of the equality recursion. The relation
`Generated h t d a b` tracks the hare leading coefficient h, tortoise
order t, deficit d and first two normalized middle coefficients a,b.
The word-to-recurrence implication and the constructions proving attainability
are separate written arguments.

Rudik Rompich's mathematical research project. Proof developed with OpenAI Codex.
-/

namespace MiddleBounds

def allowed3 (a : Nat) : Prop := a=3 ∨ a=5 ∨ 7 ≤ a

def allowed6 (a : Nat) : Prop := a=2 ∨ a=6 ∨ a=8 ∨ 10 ≤ a

def order (h : Nat) := if h=1 then 0 else if h=2 ∨ h=3 then 1 else 2

def bounds (h t d a b : Nat) : Prop :=
  1 ≤ a ∧
  match h with
  | 1 => d=0 ∧ a=1
  | 2 => d=0 ∧ a=2 ∧ 1 ≤ b
  | 3 => (d=0 ∧ allowed3 a) ∨
    (d=1 ∧ ((a=1 ∧ 3 ≤ b ∧ (t=0 → b≠4)) ∨ (3 ≤ a ∧ 7 ≤ 2*a+b))) ∨
    (d=2 ∧ a=1 ∧ 3 ≤ b)
  | 6 => d=0 ∨ (d=1 ∧ allowed6 a) ∨ (d=2 ∧ a=2 ∧ 7 ≤ b)
  | 9 => d=0 ∨ (d=1 ∧ allowed3 a) ∨
    (d=2 ∧ ((a=1 ∧ 6 ≤ b) ∨ (3 ≤ a ∧ 7 ≤ 2*a+b))) ∨
    (3 ≤ d ∧ d ≤ 4 ∧ 5 ≤ 2*a+b)
  | _ => False

def admissible (h : Nat) := h=1 ∨ h=2 ∨ h=3 ∨ h=6 ∨ h=9

/- A pad covers a lift at positive middle order and multiplication by
   a power of 1+z. At t'=0, only d=1,a=1 can need the extra restriction. -/
theorem pad {h t d a b : Nat} (ha : admissible h) (hs : bounds h t d a b)
    (u n : Nat) (hn : 0<u ∨ 2≤n ∨ 2≤a ∨ d=0) : bounds h u d a (b+n) := by
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp only [bounds, allowed3, allowed6] at * <;> omega

theorem drop {h t d a b : Nat} (ha : admissible h) (hs : bounds h t d a b)
    (hd : d=t+order h) (hp : 1 ≤ d) (u n : Nat) : bounds h u (d-1) (2*a+b) n := by
  rcases ha with rfl|rfl|rfl|rfl|rfl <;>
    simp [bounds, order, allowed3, allowed6] at * <;> omega

def doubleRule (v a b a' b' : Nat) : Prop :=
  (v=0 ∧ 3*a+3*b ≤ a') ∨ (v=1 ∧ a'=3*a+b ∧ 1 ≤ b') ∨
  (2 ≤ v ∧ a'=a ∧ 3*a+b ≤ b')

theorem double {h t d a b v a' b' : Nat} (hk : h=1 ∨ h=2 ∨ h=3)
    (hs : bounds h t d a b) (ht : 1 ≤ t) (hv : v+d=t+order h)
    (hr : doubleRule v a b a' b') :
    bounds (h*3) (t-1) (d+min v 2) a' b' := by
  rcases hk with rfl|rfl|rfl <;>
    simp [bounds, order, allowed3, allowed6, doubleRule] at * <;> omega

theorem combine6 {t u d e a b x y : Nat} (h2 : bounds 2 t d a b)
    (h3 : bounds 3 u e x y) (s : Nat) :
    bounds 6 s (d+e) (a*x) (a*y+b*x) := by
  simp only [bounds] at h2 h3
  obtain ⟨_,rfl,rfl,hb⟩ := h2
  simp only [bounds, allowed6]
  rcases h3.2 with ⟨rfl, _⟩|⟨rfl, h⟩|⟨rfl, rfl, hy⟩
  · omega
  · omega
  · simp only [Nat.mul_one]
    exact ⟨by decide, Or.inr (Or.inr ⟨True.intro, True.intro,by omega⟩)⟩

theorem productLower {a x : Nat} (ha : 3 ≤ a) (hx : 3 ≤ x) : 9 ≤ a*x :=
  Nat.mul_le_mul ha hx

theorem combine9 {t u d e a b x y : Nat} (h1 : bounds 3 t d a b)
    (h2 : bounds 3 u e x y) (s : Nat) :
    bounds 9 s (d+e) (a*x) (a*y+b*x) := by
  have hp := Nat.mul_le_mul h1.1 h2.1
  have hy := Nat.mul_le_mul_right y h1.1
  have hb := Nat.mul_le_mul_left b h2.1
  simp only [Nat.one_mul, Nat.mul_one] at hp hy hb
  refine ⟨hp, ?_⟩
  simp only [bounds] at h1 h2
  rcases h1.2 with ⟨rfl, ha⟩|⟨rfl, ha⟩|⟨rfl, rfl, ha⟩ <;>
    rcases h2.2 with ⟨rfl, hx⟩|⟨rfl, hx⟩|⟨rfl, rfl, hx⟩
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rcases hx with ⟨rfl, _⟩|⟨hx, _⟩
    · simpa only [Nat.mul_one] using ha
    · exact Or.inr (Or.inr (Nat.le_trans (by decide) (productLower (by unfold allowed3 at ha; omega) hx)))
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ?_⟩))
    unfold allowed3 at ha
    rw [Nat.mul_one]
    omega
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rcases ha with ⟨rfl, _⟩|⟨ha, _⟩
    · simpa only [Nat.one_mul] using hx
    · exact Or.inr (Or.inr (Nat.le_trans (by decide) (productLower ha (by unfold allowed3 at hx; omega))))
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
    rcases ha with ⟨rfl,ha,_⟩|⟨ha,ha'⟩ <;> rcases hx with ⟨rfl,hx,_⟩|⟨hx,hx'⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · rw [Nat.one_mul]
      exact Or.inr ⟨hx, by omega⟩
    · rw [Nat.mul_one]
      exact Or.inr ⟨ha, by omega⟩
    · have h := productLower ha hx
      exact Or.inr (by omega)
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ?_⟩))
    unfold allowed3 at hx
    rw [Nat.one_mul]
    omega
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

inductive Generated : Nat → Nat → Nat → Nat → Nat → Prop where
  | one (n : Nat) : Generated 1 0 0 1 n
  | two : Generated 2 0 0 2 1
  | three : Generated 3 0 0 3 3
  | seed : Generated 3 0 1 1 3
  | pad {h t d a b u n : Nat} (ha : admissible h)
      (p : Generated h t d a b) (hn : 0<u ∨ 2≤n ∨ 2≤a ∨ d=0) :
      Generated h u d a (b+n)
  | drop {h t d a b : Nat} (ha : admissible h)
      (p : Generated h t d a b) (hd : d=t+order h) (hp : 1 ≤ d) (u n : Nat) :
      Generated h u (d-1) (2*a+b) n
  | double {h t d a b v a' b' : Nat} (hk : h=1 ∨ h=2 ∨ h=3)
      (p : Generated h t d a b) (ht : 1 ≤ t) (hv : v+d=t+order h)
      (hr : doubleRule v a b a' b') :
      Generated (h*3) (t-1) (d+min v 2) a' b'
  | combine6 {t u d e a b x y : Nat}
      (p : Generated 2 t d a b) (q : Generated 3 u e x y) (s : Nat) :
      Generated 6 s (d+e) (a*x) (a*y+b*x)
  | combine9 {t u d e a b x y : Nat}
      (p : Generated 3 t d a b) (q : Generated 3 u e x y) (s : Nat) :
      Generated 9 s (d+e) (a*x) (a*y+b*x)

theorem invariant {h t d a b : Nat} (hg : Generated h t d a b) : bounds h t d a b := by
  induction hg with
  | one n => exact ⟨Nat.le_refl _,rfl,rfl⟩
  | two => exact ⟨by decide,rfl,rfl,by decide⟩
  | three => exact ⟨by decide,Or.inl ⟨rfl,Or.inl rfl⟩⟩
  | seed => exact ⟨by decide,Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,by decide,by decide⟩⟩)⟩
  | pad ha _ hn ih => exact pad ha ih _ _ hn
  | drop ha _ hd hp _ _ ih => exact drop ha ih hd hp _ _
  | double hk _ ht hv hr ih => exact double hk ih ht hv hr
  | combine6 _ _ s ih ij => exact combine6 ih ij s
  | combine9 _ _ s ih ij => exact combine9 ih ij s

def middle (d a b c : Nat) :=
  if d=0 then 0 else if d=1 then a else if d=2 then 3*a+b else 3*a+3*b+c

theorem six {d a b : Nat} (hg : Generated 6 1 d a b) (c : Nat) :
    middle d a b c = 0 ∨ allowed6 (middle d a b c) := by
  have h := invariant hg
  simp only [bounds,allowed6] at h
  unfold allowed6 middle
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem nine {d a b : Nat} (hg : Generated 9 1 d a b) (c : Nat) :
    middle d a b c = 0 ∨ allowed3 (middle d a b c) := by
  have h := invariant hg
  simp only [bounds,allowed3] at h
  unfold allowed3 middle
  split
  · omega
  · split
    · omega
    · split <;> omega

end MiddleBounds

#print axioms MiddleBounds.six
#print axioms MiddleBounds.nine
