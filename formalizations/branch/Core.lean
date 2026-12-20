import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Modular branch thresholds. Internally the sum is multiplied by 48.
The second argument of valF and slope is a chosen inverse. -/
namespace Branch
variable {R S : Type} [CommRing R] [CommRing S]

def valF (x y : R) : R := x*x+2-3*(y*y)
def slope (x y : R) : R := x*x+3*(y*y)

inductive Reach {R : Type} [CommRing R] : ℕ → R → R → Prop
  | nil : Reach 0 1 0
  | cons {n : ℕ} {h v : R} (x y : R) (inv : x*y=1) (prev : Reach n h v) :
      Reach (n+1) (x*h) (valF x y+v)

def Regular (r : ℕ) (H V : R) : Prop :=
  ∃ x y z w h v : R, x*y = 1 ∧ z*w = 1 ∧ IsUnit (slope x y - slope z w) ∧
  Reach (r-2) h v ∧ x*(z*h) = H ∧ valF x y + (valF z w + v) = V

def Universal (r c : ℕ) : Prop :=
  ∀ (m : ℕ), 1 < m → m.Coprime 6 → ∀ H v : ZMod m, IsUnit H →
    ∃ j : ℕ, j ≤ c ∧ j ≤ r ∧ Reach r H (48*v - 96*(j : ZMod m))

def Good (r c : ℕ) : Prop :=
  ∀ H₅ v₅ : ZMod 5, ∀ H₇ v₇ : ZMod 7, IsUnit H₅ → IsUnit H₇ →
  ∃ j : ℕ, j ≤ c ∧ j ≤ r ∧
    Regular r H₅ (v₅ - 96*(j : ZMod 5)) ∧ Regular r H₇ (v₇ - 96*(j : ZMod 7))

theorem Reach.map {n : ℕ} {h v : R} (a : Reach n h v) (f : R →+* S) :
    Reach n (f h) (f v) := by
  induction a with
  | nil => simp only [map_one, map_zero]; exact .nil
  | cons x y hi _ ih =>
    simpa only [valF, map_mul, map_add, map_sub, map_ofNat] using
      Reach.cons (f x) (f y) (by rw [← map_mul, hi, map_one]) ih

theorem Reach.pad {n : ℕ} {h v : R} (a : Reach n h v) : Reach (n+1) h v := by
  simpa [valF, show (1:R)+2-3=0 by ring] using Reach.cons (1:R) 1 (by simp) a

theorem Regular.toReach {r : ℕ} {h v : R} (a : Regular r h v) (hr : 2 ≤ r) : Reach r h v := by
  obtain ⟨x,y,z,w,b,u,hx,hz,_,rest,rfl,rfl⟩ := a
  have out := Reach.cons x y hx (Reach.cons z w hz rest)
  rwa [show r-2+1+1=r by omega] at out

theorem Regular.pad {r : ℕ} {h v : R} (a : Regular r h v) (hr : 2 ≤ r) : Regular (r+1) h v := by
  obtain ⟨x,y,z,w,b,u,hx,hz,hs,rest,rfl,rfl⟩ := a
  exact ⟨x,y,z,w,b,u,hx,hz,hs,by rw [show r+1-2=r-2+1 by omega]; exact rest.pad,rfl,rfl⟩
end Branch
