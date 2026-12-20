import Core

/-! Connect the scaled inductive certificate to the original modular question.
Multiplication by the inverse of 48 is valid even at composite moduli once
coprimality with six has been checked. No field assumption is used. -/

namespace Branch
variable {m : ℕ}

/-- The normalized contribution of a branch. -/
def branchValue (x : (ZMod m)ˣ) : ZMod m :=
  ((x : ZMod m)^2 + 2 - 3 * (↑(x⁻¹) : ZMod m)^2) * (48 : ZMod m)⁻¹

/-- The original equation, with repeated parameters allowed. The same
correction count applies to the entire modulus. -/
def ListUniversal (r c : ℕ) : Prop :=
  ∀ (m : ℕ), 1 < m → m.Coprime 6 → ∀ H v : ZMod m, IsUnit H →
    ∃ j : ℕ, j ≤ c ∧ j ≤ r ∧ ∃ xs : List (ZMod m)ˣ, xs.length = r ∧
      (↑xs.prod : ZMod m) = H ∧ (xs.map branchValue).sum + 2 * (j : ZMod m) = v

theorem mul48_inv (hc : m.Coprime 6) : (48 : ZMod m) * (48 : ZMod m)⁻¹ = 1 := by
  have h48 : m.Coprime 48 := Nat.Coprime.of_dvd_right (by decide : 48 ∣ 6^4) (hc.pow_right 4)
  simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 48 h48.symm

theorem scale_branch (hc : m.Coprime 6) (x : (ZMod m)ˣ) :
    48 * branchValue x = valF (x : ZMod m) (↑(x⁻¹)) := by
  unfold branchValue valF
  rw [mul_left_comm,mul48_inv hc,mul_one,sq,sq]

theorem reach_iff_list (hc : m.Coprime 6) (r : ℕ) (H w : ZMod m) :
    Reach r H w ↔ ∃ xs : List (ZMod m)ˣ, xs.length = r ∧
      (↑xs.prod : ZMod m) = H ∧ 48 * (xs.map branchValue).sum = w := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons a b hab _ ih =>
      obtain ⟨xs,rfl,rfl,rfl⟩ := ih
      let x := Units.mkOfMulEqOne a b hab
      refine ⟨x :: xs,rfl,rfl,?_⟩
      rw [List.map_cons,List.sum_cons,mul_add,scale_branch hc]
      rfl
  · rintro ⟨xs,rfl,rfl,rfl⟩
    induction xs with
    | nil => simp only [List.length_nil,List.prod_nil,Units.val_one,List.map_nil,List.sum_nil,mul_zero]
             exact Reach.nil
    | cons x xs ih =>
      rw [List.length_cons,List.prod_cons,Units.val_mul,List.map_cons,List.sum_cons,
          mul_add,scale_branch hc]
      exact Reach.cons (x : ZMod m) (↑(x⁻¹)) x.mul_inv ih

theorem universal_iff_list (r c : ℕ) : Universal r c ↔ ListUniversal r c := by
  constructor
  · intro h m hm hc H v hu
    obtain ⟨j,hj,hjr,hreach⟩ := h m hm hc H v hu
    obtain ⟨xs,hlen,hprod,hsum⟩ := (reach_iff_list hc _ _ _).mp hreach
    refine ⟨j,hj,hjr,xs,hlen,hprod,?_⟩
    apply (IsUnit.of_mul_eq_one _ (mul48_inv hc)).mul_right_inj.mp
    rw [mul_add,hsum]
    ring
  · intro h m hm hc H v hu
    obtain ⟨j,hj,hjr,xs,hlen,hprod,hsum⟩ := h m hm hc H v hu
    refine ⟨j,hj,hjr,(reach_iff_list hc _ _ _).mpr ⟨xs,hlen,hprod,?_⟩⟩
    rw [← hsum]
    ring

/-- Normalized second coordinate from a raw triple. -/
def cutInvariant (H d e : ZMod m) : ZMod m :=
  (2 * H * e - d*(d+H)) * (H^2)⁻¹

/-- For each choice of the first two coefficients, the normalized second
coordinate is equivalent to prescribing the third coefficient. -/
theorem invariant_iff (hc : m.Coprime 6) (H d e v : ZMod m) (hu : IsUnit H) :
    cutInvariant H d e = v ↔ e = (H^2*v + d*(d+H)) * (2*H)⁻¹ := by
  have h2 : IsUnit (2 : ZMod m) := by
    have h2m : m.Coprime 2 := Nat.Coprime.of_dvd_right (by decide : 2∣6) hc
    apply IsUnit.of_mul_eq_one ((2 : ZMod m)⁻¹)
    simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 h2m.symm
  have hh := h2.mul hu
  have hs := hu.pow 2
  unfold cutInvariant
  rw [← hs.mul_left_inj, ← hh.mul_left_inj (b:=e)]
  rw [mul_assoc _ (H^2)⁻¹, mul_comm (H^2)⁻¹, ZMod.mul_inv_of_unit _ hs, mul_one]
  rw [mul_assoc _ (2*H)⁻¹, mul_comm (2*H)⁻¹, ZMod.mul_inv_of_unit _ hh, mul_one]
  rw [sub_eq_iff_eq_add,mul_comm (2*H) e,mul_comm v (H^2)]

end Branch
