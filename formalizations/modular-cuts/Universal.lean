import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
Algebraic separation of the two channels. This file proves a formal series
identity over every commutative ring. The combinatorial realization of jets,
including the construction of the separating word, is in the written proof.
-/

open PowerSeries

namespace ModularCuts
noncomputable section
variable {R : Type*} [CommRing R]

def shift (f : R⟦X⟧) : R⟦X⟧ := mk fun n => coeff (n+1) f

theorem times_shift (f : R⟦X⟧) : X * shift f = f - C (constantCoeff f) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp [coeff_succ_X_mul, shift, coeff_mk]

theorem shift_add (f g : R⟦X⟧) : shift (f + X * g) = shift f + g := by
  apply PowerSeries.X_mul_injective
  simp only [mul_add, times_shift, map_add, map_mul, constantCoeff_X, zero_mul, add_zero]
  ring

def lift (z f : R⟦X⟧) := z * shift f

def pre (a : R) (f : R⟦X⟧) := C a + X * ((1-X) * f)

@[simp] lemma pre_zero (a : R) (f : R⟦X⟧) : constantCoeff (pre a f) = a := by
  simp [pre]

lemma lift_pre {z : R⟦X⟧} (hz : z * (1-X) = 1) (a : R) (f : R⟦X⟧) :
    lift z (pre a f) = f := by
  have h : shift (C a) = 0 := by
    apply PowerSeries.ext
    intro n
    simp [shift, coeff_mk]
  rw [pre, lift, shift_add, h, zero_add, ← mul_assoc, hz, one_mul]

private theorem combine {z A B D E f q : R⟦X⟧}
    (hz : z * (1-X) = 1) (hi : D * E = 1)
    (h : f * A + shift f * D = (1-X) * q)
    (hb : B = 1 + X * (A * E)) :
    D * lift z (f * B) = q := by
  rw [hb, show f * (1 + X * (A * E)) = f + X * (f * (A * E)) by ring,
    lift, shift_add]
  calc
    _ = z * (f * A * (D * E) + shift f * D) := by ring
    _ = q := by rw [hi, mul_one, h, ← mul_assoc, hz, one_mul]

/-- A unit determinant separates arbitrary series h,t using the same
    two diagonal multipliers with constant 1 and the same two lifts. -/
theorem separate (z x y h t : R⟦X⟧) (hz : z * (1-X) = 1)
    (hd : IsUnit (constantCoeff x * constantCoeff (shift y)
      - constantCoeff y * constantCoeff (shift x))) :
    ∃ B D : R⟦X⟧, constantCoeff B = 1 ∧ constantCoeff D = 1 ∧
      lift z (D * lift z (x * B)) = h ∧ lift z (D * lift z (y * B)) = t := by
  let det := x * shift y - y * shift x
  have hu : IsUnit det := by
    rw [isUnit_iff_constantCoeff]
    simpa [det] using hd
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  let p := pre (constantCoeff (shift x)) h
  let q := pre (constantCoeff (shift y)) t
  let A := (1-X) * (p * shift y - q * shift x) * v
  let D := (1-X) * (x * q - y * p) * v
  have hD : constantCoeff D = 1 := by
    have hc := congrArg (constantCoeff (R := R)) hv
    simpa [det,D,p,q] using hc
  have hd' : IsUnit D := by rw [isUnit_iff_constantCoeff, hD]; exact isUnit_one
  obtain ⟨E,hE⟩ := hd'.exists_right_inv
  let B := 1 + X * (A * E)
  refine ⟨B,D,by simp [B],hD,?_,?_⟩
  · have eq : x * A + shift x * D = (1-X) * p := by
      calc
        _ = (1-X) * p * (det * v) := by unfold A D det; ring
        _ = _ := by rw [hv, mul_one]
    rw [combine hz hE eq (show B = _ from rfl)]
    exact lift_pre hz _ _
  · have eq : y * A + shift y * D = (1-X) * q := by
      calc
        _ = (1-X) * q * (det * v) := by unfold A D det; ring
        _ = _ := by rw [hv, mul_one]
    rw [combine hz hE eq (show B = _ from rfl)]
    exact lift_pre hz _ _

theorem seed_det (x y : R⟦X⟧) (hx : constantCoeff x = 9)
    (hy : constantCoeff y = 7) (hx' : constantCoeff (shift x) = 40)
    (hy' : constantCoeff (shift y) = 31) :
    IsUnit (constantCoeff x * constantCoeff (shift y)
      - constantCoeff y * constantCoeff (shift x)) := by
  rw [hx,hy,hx',hy',show (9:R)*31-7*40 = -1 by ring]
  exact isUnit_one.neg

end
end ModularCuts
#print axioms ModularCuts.separate
#print axioms ModularCuts.seed_det
