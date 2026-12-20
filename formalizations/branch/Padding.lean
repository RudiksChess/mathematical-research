import Normalization

/-!
Arithmetic of the first three coefficients in the branch family. This file
models multiplication through degree two, independent of the word recurrence.
-/
namespace Branch

variable {m : ℕ}

theorem odd_representative (hm : 1 < m) (hc : m.Coprime 6) (x : ZMod m) :
    ∃ q : ℕ, 9 ≤ q ∧ Odd q ∧ (q : ZMod m) = x := by
  haveI : NeZero m := ⟨by omega⟩
  have h2m : m.Coprime 2 := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) hc
  have h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
    simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 h2m.symm
  let y := (x-1)*(2 : ZMod m)⁻¹
  refine ⟨2*(y.val+4*m)+1,by omega,odd_two_mul_add_one _,?_⟩
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,mul_zero,
    add_zero,ZMod.natCast_zmod_val,Nat.cast_one]
  unfold y
  rw [mul_left_comm,h2,mul_one,sub_add_cancel]

theorem padding_exists (hm : 1 < m) (H d D : ZMod m) (hu : IsUnit H) (r : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ D + H * ((3*r+s : ℕ) : ZMod m) = d := by
  haveI : NeZero m := ⟨by omega⟩
  let y := H⁻¹*(d-D) - ((3*r : ℕ) : ZMod m)
  refine ⟨y.val+m,by omega,?_⟩
  rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
  unfold y
  rw [add_sub_cancel,←mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul,add_sub_cancel]

namespace Padding

structure Triple (R : Type) where
  h : R
  d : R
  e : R

variable {R : Type} [CommRing R]

def mul (a b : Triple R) : Triple R :=
  ⟨a.h*b.h,a.h*b.d+a.d*b.h,a.h*b.e+a.d*b.d+a.e*b.h⟩

def tracks (a : Triple R) (v : R) : Prop :=
  2*a.h*a.e-a.d*(a.d+a.h) = a.h^2*v

theorem tracks_mul {a b : Triple R} {u v : R}
    (ha : tracks a u) (hb : tracks b v) : tracks (mul a b) (u+v) := by
  unfold tracks at *
  simp only [mul]
  linear_combination b.h^2*ha + a.h^2*hb

/-- A single branch has count x, first coefficient (x²+6x+1)/4 and
second coefficient (x³+12x²+47x+12)/24. -/
def donor (x : (ZMod m)ˣ) : Triple (ZMod m) :=
  let t : ZMod m := x
  ⟨t,(t^2+6*t+1)*(4 : ZMod m)⁻¹,(t^3+12*t^2+47*t+12)*(24 : ZMod m)⁻¹⟩

theorem donor_tracks (hc : m.Coprime 6) (x : (ZMod m)ˣ) :
    tracks (donor x) (branchValue x) := by
  have hi : (x : ZMod m) * (↑(x⁻¹) : ZMod m) = 1 := x.mul_inv
  have h4m : m.Coprime 4 := Nat.Coprime.of_dvd_right (by decide : 4 ∣ 6^2) (hc.pow_right 2)
  have h24m : m.Coprime 24 := Nat.Coprime.of_dvd_right (by decide : 24 ∣ 6^3) (hc.pow_right 3)
  have hd : 4*(donor x).d = (x : ZMod m)^2+6*(x : ZMod m)+1 := by
    have h4 : (4 : ZMod m)*(4 : ZMod m)⁻¹ = 1 := by
      simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 4 h4m.symm
    simp only [donor]
    rw [mul_left_comm,h4,mul_one]
  have he : 24*(donor x).e = (x : ZMod m)^3+12*(x : ZMod m)^2+47*(x : ZMod m)+12 := by
    have h24 : (24 : ZMod m)*(24 : ZMod m)⁻¹ = 1 := by
      simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 24 h24m.symm
    simp only [donor]
    rw [mul_left_comm,h24,mul_one]
  have hv := scale_branch hc x
  unfold valF at hv
  unfold tracks
  rw [show (donor x).h=(x : ZMod m) from rfl]
  apply (IsUnit.of_mul_eq_one _ (mul48_inv hc)).mul_right_inj.mp
  linear_combination 4*(x : ZMod m)*he -
      3*(4*(donor x).d + ((x : ZMod m)^2 + 6*(x : ZMod m) + 1) + 4*(x : ZMod m))*hd -
      (x : ZMod m)^2*hv + 3*((x : ZMod m)*(↑(x⁻¹) : ZMod m)+1)*hi

def donors : List (ZMod m)ˣ → Triple (ZMod m)
  | [] => ⟨1,0,0⟩
  | x::xs => mul (donor x) (donors xs)

theorem donors_h (xs : List (ZMod m)ˣ) : (donors xs).h = (xs.prod : ZMod m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [donors,mul,donor,ih]

theorem donors_tracks (hc : m.Coprime 6) (xs : List (ZMod m)ˣ) :
    tracks (donors xs) (xs.map branchValue).sum := by
  induction xs with
  | nil => simp [donors,tracks]
  | cons x xs ih =>
    rw [donors,List.map_cons,List.sum_cons]
    exact tracks_mul (donor_tracks hc x) ih

/-- The common multiplier z^t K^j has first three coefficients
1, t and t(t+1)/2+j. -/
def correction (t j : ZMod m) : Triple (ZMod m) :=
  ⟨1,t,t*(t+1)*(2 : ZMod m)⁻¹+j⟩

theorem correction_tracks (hc : m.Coprime 6) (t j : ZMod m) :
    tracks (correction t j) (2*j) := by
  have h2m : m.Coprime 2 := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) hc
  have h2 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
    simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 h2m.symm
  simp only [tracks,correction]
  linear_combination (t*(t+1))*h2

def padded (xs : List (ZMod m)ˣ) (j s : ℕ) : Triple (ZMod m) :=
  mul (donors xs) (correction ((3*xs.length+s : ℕ) : ZMod m) (j : ZMod m))

theorem padded_tracks (hc : m.Coprime 6) (xs : List (ZMod m)ˣ) (j s : ℕ) :
    tracks (padded xs j s) ((xs.map branchValue).sum+2*(j : ZMod m)) :=
  tracks_mul (donors_tracks hc xs) (correction_tracks hc _ _)

theorem padded_h (xs : List (ZMod m)ˣ) (j s : ℕ) :
    (padded xs j s).h = (xs.prod : ZMod m) := by
  simp [padded, mul, correction, donors_h]

theorem padded_d (xs : List (ZMod m)ˣ) (j s : ℕ) :
    (padded xs j s).d = (donors xs).d + (xs.prod : ZMod m)*((3*xs.length+s : ℕ) : ZMod m) := by
  simp [padded, mul, correction, donors_h,add_comm]

end Padding
open Padding

/-- Exact prescription of the three raw coefficients by multiplication of
truncated triples. Every chosen residue has an admissible odd representative. -/
def RawUniversal (r c : ℕ) : Prop :=
  ∀ (m : ℕ), 1 < m → m.Coprime 6 → ∀ H d e : ZMod m, IsUnit H →
    ∃ j s : ℕ, j ≤ c ∧ j ≤ r ∧ 2 ≤ s ∧ ∃ xs : List (ZMod m)ˣ,
      xs.length = r ∧ (∀ x ∈ xs, ∃ q : ℕ, 9 ≤ q ∧ Odd q ∧ (q : ZMod m) = (x : ZMod m)) ∧
      (padded xs j s).h = H ∧ (padded xs j s).d = d ∧ (padded xs j s).e = e

theorem universal_iff_raw (r c : ℕ) : Universal r c ↔ RawUniversal r c := by
  rw [universal_iff_list]
  constructor
  · intro h m hm hc H d e hu
    obtain ⟨j,hj,hjr,xs,hlen,hprod,hsum⟩ := h m hm hc H (cutInvariant H d e) hu
    obtain ⟨s,hs,hD⟩ := padding_exists hm H d (donors xs).d hu xs.length
    have hh := (padded_h xs j s).trans hprod
    have hd : (padded xs j s).d = d := by rw [padded_d,hprod,hD]
    refine ⟨j,s,hj,hjr,hs,xs,hlen,fun x _ => odd_representative hm hc x,hh,hd,?_⟩
    have eq := padded_tracks hc xs j s
    unfold tracks at eq
    rw [hh,hd,hsum] at eq
    have he : cutInvariant H d (padded xs j s).e = cutInvariant H d e := by
      unfold cutInvariant
      rw [eq]
      rw [mul_comm (H^2),mul_assoc,ZMod.mul_inv_of_unit _ (hu.pow 2),mul_one]
      rfl
    exact ((invariant_iff hc H d _ _ hu).mp he).trans
      ((invariant_iff hc H d _ _ hu).mp rfl).symm
  · intro h m hm hc H v hu
    let e := (H^2*v + 0*(0+H)) * (2*H)⁻¹
    obtain ⟨j,s,hj,hjr,hs,xs,hlen,_,hh,hd,he⟩ := h m hm hc H 0 e hu
    refine ⟨j,hj,hjr,xs,hlen,(padded_h xs j s).symm.trans hh,?_⟩
    have eq := padded_tracks hc xs j s
    unfold tracks at eq
    rw [hh,hd,he] at eq
    have hv : cutInvariant H 0 e = v := (invariant_iff hc H 0 e v hu).mpr rfl
    unfold cutInvariant at hv
    rw [eq,mul_comm (H^2),mul_assoc,ZMod.mul_inv_of_unit _ (hu.pow 2),mul_one] at hv
    exact hv

end Branch
