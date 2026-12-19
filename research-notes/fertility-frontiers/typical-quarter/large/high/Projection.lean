import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination

open Finset

namespace Typical.Projection

/-- Discrete Cauchy–Schwarz allowing inequality at each point. -/
private theorem cs {ι : Type*} (s : Finset ι) (r f g : ι → ℕ)
    (h : ∀ i ∈ s, r i ^ 2 ≤ f i * g i) :
    (∑ i ∈ s, r i) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  have aux : ∀ i ∈ s, ∀ j ∈ s, 2 * (r i * r j) ≤ f i * g j + g i * f j := by
    intro i hi j hj
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    calc
      _ = 4 * (r i ^ 2 * r j ^ 2) := by ring
      _ ≤ 4 * (f i * g i * (f j * g j)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (h i hi) (h j hj))
      _ = 4 * (f i * g j) * (g i * f j) := by ring
      _ ≤ _ := four_mul_le_sq_add _ _
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, 2 * (r i * r j) := by
      rw [sq, sum_mul_sum]
      simp_rw [mul_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j + g i * f j) :=
      sum_le_sum fun i hi => sum_le_sum (aux i hi)
    _ = _ := by simp_rw [sum_add_distrib, ← sum_mul_sum]; ring

variable {R : Type*} [DecidableEq R]

private def vertical (D : Finset R) (x : R → R) : Finset (R × R) :=
  (D ×ˢ D).filter fun y => x y.1 = x y.2

private theorem vertical_lower (D S : Finset R) (x : R → R) (hx : ∀ d ∈ D, x d ∈ S) :
    D.card ^ 2 ≤ S.card * (vertical D x).card := by
  let F (t : R) := D.filter fun d => x d = t
  have h₁ : D.card = ∑ t ∈ S, (F t).card := card_eq_sum_card_fiberwise (f := x) hx
  have h₂ : (vertical D x).card = ∑ t ∈ S, (F t).card ^ 2 := by
    have hm : Set.MapsTo (fun y : R × R => x y.1) (vertical D x) S := by
      intro y hy
      exact hx _ (mem_product.mp (mem_filter.mp hy).1).1
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl fun t _ => ?_
    have eq : (vertical D x).filter (fun y => x y.1 = t) = F t ×ˢ F t := by
      ext y
      simp only [vertical, F, mem_filter, mem_product]
      grind
    rw [eq, card_product, sq]
  rw [h₁, h₂]
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) (fun t => (F t).card)

variable [CommRing R] [IsDomain R]

private theorem scaled_fibers (I : Finset R) (P : Finset (R × R)) (g : R × R → R)
    (c : R) (hc : c ≠ 0) :
    (∑ t ∈ I, (P.filter fun y => g y = c*t).card) ≤ P.card := by
  have hinj : Set.InjOn (fun t => c*t) I := fun _ _ _ _ h => mul_left_cancel₀ hc h
  have h := sum_card_fiberwise_eq_card_filter P (I.image (fun t => c*t)) g
  rw [sum_image hinj] at h
  rw [h]
  exact card_filter_le _ _

/-- Four projections suffice. This sharper estimate allows unequal image sizes. -/
theorem mixed (D S₀ S₂ S₃ S₄ : Finset R) (x : R → R)
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (hx : ∀ d ∈ D, x d ∈ S₀)
    (hx2 : ∀ d ∈ D, x d + 2*d ∈ S₂)
    (hx3 : ∀ d ∈ D, x d + 3*d ∈ S₃)
    (hx4 : ∀ d ∈ D, x d + 4*d ∈ S₄) :
    D.card ^ 4 ≤ S₀.card^2 * S₂.card^2 * S₃.card^2 * S₄.card := by
  let V := vertical D x
  let ν (y : R × R) := x y.1 + 2*y.1 + y.2
  let I := V.image ν
  let W (t : R) := V.filter fun y => ν y = t
  let P := S₃ ×ˢ S₃
  let Q := S₄ ×ˢ S₂
  let A (t : R) := P.filter fun y => 2*y.1 + y.2 = 3*t
  let B (t : R) := Q.filter fun y => y.1 + y.2 = 2*t
  have desc (t : R) (y : R × R) (hy : y ∈ W t) :
      y.1 ∈ D ∧ y.2 ∈ D ∧ x y.1 = x y.2 ∧ x y.1 + 2*y.1 + y.2 = t := by
    simp only [W, V, vertical, ν, mem_filter, mem_product] at hy
    exact ⟨hy.1.1.1, hy.1.1.2, hy.1.2, hy.2⟩
  have small (t : R) : (W t).card ≤ S₂.card := by
    refine card_le_card_of_injOn (fun y => x y.1 + 2*y.1) ?_ ?_
    · exact fun y hy => hx2 _ (desc t y hy).1
    · intro y hy z hz h
      dsimp at h
      obtain ⟨_,_,ey,ty⟩ := desc t y hy
      obtain ⟨_,_,ez,tz⟩ := desc t z hz
      have e : y.2 = z.2 := by
        rw [h] at ty
        exact add_left_cancel (ty.trans tz.symm)
      have d : y.1 = z.1 := by
        rw [ey, ez, e] at h
        exact mul_left_cancel₀ h2 (add_left_cancel h)
      exact Prod.ext d e
  have pairs (t : R) : (W t).card ≤ (A t).card * (B t).card := by
    rw [← card_product]
    refine card_le_card_of_injOn
      (fun y => ((x y.1 + 3*y.1, x y.1 + 3*y.2), (x y.1 + 4*y.1, x y.1 + 2*y.2))) ?_ ?_
    · intro y hy
      obtain ⟨i,j,e,f⟩ := desc t y hy
      apply mem_product.mpr
      constructor
      · refine mem_filter.mpr ⟨mem_product.mpr ⟨hx3 _ i, ?_⟩, ?_⟩
        · dsimp; rw [e]; exact hx3 _ j
        · dsimp; rw [← f]; ring
      · refine mem_filter.mpr ⟨mem_product.mpr ⟨hx4 _ i, ?_⟩, ?_⟩
        · dsimp; rw [e]; exact hx2 _ j
        · dsimp; rw [← f]; ring
    · intro y _ z _ h
      simp only [Prod.mk.injEq] at h
      apply Prod.ext
      · linear_combination h.2.1 - h.1.1
      · linear_combination h.1.2 - h.2.2
  have fiber (t : R) (_ : t ∈ I) :
      (W t).card ^ 2 ≤ (S₂.card * (A t).card) * (B t).card := by
    rw [sq, mul_assoc]
    exact Nat.mul_le_mul (small t) (pairs t)
  have hA : (∑ t ∈ I, (A t).card) ≤ P.card :=
    scaled_fibers I P (fun y => 2*y.1 + y.2) 3 h3
  have hB : (∑ t ∈ I, (B t).card) ≤ Q.card :=
    scaled_fibers I Q (fun y => y.1 + y.2) 2 h2
  have vbound : V.card ^ 2 ≤ S₂.card^2 * S₃.card^2 * S₄.card := by
    have h := cs I (fun t => (W t).card) (fun t => S₂.card * (A t).card)
      (fun t => (B t).card) fiber
    rw [← mul_sum] at h
    rw [card_eq_sum_card_image ν V]
    refine h.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hB).trans_eq ?_)
    dsimp [P,Q]; rw [card_product, card_product]; ring
  calc
    _ = (D.card ^ 2)^2 := by ring
    _ ≤ (S₀.card * V.card)^2 := Nat.pow_le_pow_left (vertical_lower D S₀ x hx) 2
    _ = S₀.card^2 * V.card^2 := mul_pow _ _ _
    _ ≤ S₀.card^2 * (S₂.card^2 * S₃.card^2 * S₄.card) := Nat.mul_le_mul_left _ vbound
    _ = _ := by ring

/-- Five consecutive projections landing in S imply the desired bound. Slope one is unused. -/
theorem five (D S : Finset R) (x : R → R)
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (hx : ∀ d ∈ D, x d ∈ S)
    (hx2 : ∀ d ∈ D, x d + 2*d ∈ S)
    (hx3 : ∀ d ∈ D, x d + 3*d ∈ S)
    (hx4 : ∀ d ∈ D, x d + 4*d ∈ S) :
    D.card ^ 4 ≤ S.card ^ 7 := by
  exact (mixed D S S S S x h2 h3 hx hx2 hx3 hx4).trans_eq (by ring)

/-- The variant for a set S of nonzero offsets. Only the slopes 0, 2, 3, 4 are used. -/
theorem nonzero (D S : Finset R) (x : R → R)
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (hits : ∀ d ∈ D, ∀ i ∈ ({0, 2, 3, 4} : Finset R), x d + i*d ≠ 0 → x d + i*d ∈ S) :
    D.card ^ 4 ≤ (S.card + 1)^7 := by
  have all (d : R) (hd : d ∈ D) (i : R) (hi : i ∈ ({0, 2, 3, 4} : Finset R)) :
      x d + i*d ∈ insert 0 S := by
    rw [mem_insert]
    exact or_iff_not_imp_left.mpr (hits d hd i hi)
  refine (five D (insert 0 S) x h2 h3 ?_ ?_ ?_ ?_).trans
    (Nat.pow_le_pow_left (card_insert_le _ _) _)
  · exact fun d hd => by simpa using all d hd 0 (by simp)
  · exact fun d hd => all d hd 2 (by simp)
  · exact fun d hd => all d hd 3 (by simp)
  · exact fun d hd => all d hd 4 (by simp)

end Typical.Projection

#print axioms Typical.Projection.mixed
#print axioms Typical.Projection.five
#print axioms Typical.Projection.nonzero
