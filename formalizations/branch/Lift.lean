import Core

/-! Hensel lifting. Over any square-zero thickening with 2 invertible, a
regular tuple lifts to every prescribed lift of both outputs. -/
namespace Branch
variable {R S : Type} [CommRing R] [CommRing S]

structure Thick (f : R →+* S) : Prop where
  onto : Function.Surjective f
  zero : ∀ {a b}, f a = 0 → f b = 0 → a*b = 0

variable {f : R →+* S}

theorem Thick.pair (t : Thick f) {x y : S} (h : x*y=1) :
    ∃ a b : R, f a=x ∧ f b=y ∧ a*b=1 := by
  obtain ⟨a,rfl⟩ := t.onto x
  obtain ⟨b,rfl⟩ := t.onto y
  have z : f (1-a*b) = 0 := by simp [h]
  exact ⟨a,b*(2-a*b),rfl,by simp [h,map_ofNat, show (2:S)-1=1 by ring],
    by linear_combination -t.zero z z⟩

theorem Thick.unit (t : Thick f) (x : R) (h : IsUnit (f x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨b,rfl⟩ := t.onto y
  have z : f (1-x*b)=0 := by simp [hy]
  exact isUnit_iff_exists_inv.mpr ⟨b*(2-x*b),by linear_combination -t.zero z z⟩

theorem Reach.lift (t : Thick f) {n : ℕ} {h v : S} (u : Reach n h v) :
    ∃ a b : R, f a=h ∧ f b=v ∧ Reach n a b := by
  induction u with
  | nil => exact ⟨1,0,map_one f,map_zero f,.nil⟩
  | cons x y h _ ih =>
    obtain ⟨a,b,rfl,rfl,h₁⟩ := t.pair h
    obtain ⟨c,d,rfl,rfl,h₂⟩ := ih
    exact ⟨a*c,valF a b+d,map_mul f a c,by simp [valF,map_ofNat], .cons a b h₁ h₂⟩

private theorem shift {a : R} (x y : R) (ha : a*a=0) :
    valF (x*(1+a)) (y*(1-a)) = valF x y + 2*slope x y*a := by
  unfold valF slope
  linear_combination (x*x-3*y*y)*ha

private theorem shiftInv {x y a : R} (h : x*y=1) (ha : a*a=0) :
    (x*(1+a))*(y*(1-a))=1 := by
  calc
    _ = x*y*(1-a*a) := by ring
    _ = 1 := by rw [ha,h]; simp

private theorem solve (_t : Thick f) {a b u v : R} (ha : f a = 0) (hb : f b = 0)
    (h : IsUnit (2*(u-v))) :
    ∃ i j : R, f i=0 ∧ f j=0 ∧ i+j=a ∧ 2*u*i+2*v*j=b := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp h
  let i := (b-2*v*a)*w
  have hi : f i = 0 := by simp [i,ha,hb]
  refine ⟨i,a-i,hi,by simp [ha,hi],by ring,?_⟩
  dsimp [i]
  linear_combination (b-2*v*a)*hw

theorem Regular.lift (t : Thick f) (two : IsUnit (2:R)) {r : ℕ} {H V : R}
    (hH : IsUnit H) (u : Regular r (f H) (f V)) : Regular r H V := by
  obtain ⟨x₀,y₀,z₀,w₀,h₀,v₀,hx,hz,hs,hu,eH,eV⟩ := u
  obtain ⟨x,y,rfl,rfl,hxy⟩ := t.pair hx
  obtain ⟨z,w,rfl,rfl,hzw⟩ := t.pair hz
  obtain ⟨h,v,rfl,rfl,hr⟩ := Reach.lift t hu
  obtain ⟨B,hB⟩ := isUnit_iff_exists_inv.mp hH
  let P := x*(z*h)
  let F := valF x y + (valF z w + v)
  have d : f (H-P)=0 := by simp [P,eH]
  have e : f (V-F)=0 := by
    have : f F=f V := by simpa [F,valF,map_ofNat] using eV
    simp [this]
  have u₀ : IsUnit (slope x y - slope z w) := t.unit _ (by simpa [map_ofNat,slope] using hs)
  obtain ⟨i,j,hi,hj,add,change⟩ := solve t (a := (H-P)*B) (by simp [d]) e (two.mul u₀)
  refine ⟨x*(1+i),y*(1-i),z*(1+j),w*(1-j),h,v,
    shiftInv hxy (t.zero hi hi),shiftInv hzw (t.zero hj hj),t.unit _ ?_,hr,?_,?_⟩
  · simpa [map_ofNat,slope,hi,hj] using hs
  · calc
      _ = P*(1+(i+j)+i*j) := by unfold P; ring
      _ = H := by
        rw [add,t.zero hi hj]
        linear_combination (H-P)*hB - B*t.zero d d
  · rw [shift x y (t.zero hi hi),shift z w (t.zero hj hj)]
    unfold F at change
    linear_combination change

theorem thick_zmod (p n : ℕ) [NeZero p] (hn : 0 < n) :
    Thick (ZMod.castHom (Nat.pow_dvd_pow p (show n ≤ n+1 by omega)) (ZMod (p^n))) := by
  refine ⟨ZMod.castHom_surjective _, ?_⟩
  intro a b ha hb
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at ha hb
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
  exact (Nat.pow_dvd_pow p (show n+1 ≤ n+n by omega)).trans
    (by rw [pow_add]; exact Nat.mul_dvd_mul ha hb)
end Branch
