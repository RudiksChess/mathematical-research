import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-! Integer identities for a repeated branch and one padding lift.
These statements do not assume that the initial record is prime. -/
namespace Typical.Balanced

def varN (h d e : ℤ) : ℤ := 2*h*e - d*(d+h)

def twin (h d s : ℤ) : ℤ := 2*d+s*h

/-- Twice the binary sum after padding the product of two copies and lifting.
The second coefficient of the product is 2*h*e+d*d. -/
def twiceD (h d e s : ℤ) : ℤ :=
  2*(h*twin h d s + 2*h*e + d*d + 2*h*d*s) + h*h*s*(s+1)

theorem identity (h d e s : ℤ) :
    twiceD h d e s = twin h d s * (twin h d s + 3*h) + 2*varN h d e := by
  unfold twiceD twin varN
  ring

theorem shift {x y : ℤ} (z : ℤ) (h : IsCoprime x y) : IsCoprime x (y+x*z) := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a-b*z,b,?_⟩
  calc
    _ = a*x+b*y := by ring
    _ = 1 := hab

/-- Coprimality survives despite using the same count twice. -/
theorem unit_twin {h d e s out : ℤ} (odd : IsCoprime h 2)
    (unit : IsCoprime h d) (sieve : IsCoprime (twin h d s) (2*varN h d e))
    (output : 2*out = twiceD h d e s) :
    IsCoprime (h*twin h d s) out := by
  have m : IsCoprime h (2*out) := by
    rw [output, show twiceD h d e s = 2*(d*d) +
      h*(2*twin h d s+4*e+4*d*s+h*s*(s+1)) by unfold twiceD; ring]
    exact shift _ (odd.mul_right (unit.mul_right unit))
  have n : IsCoprime (twin h d s) (2*out) := by
    rw [output, identity, add_comm]
    exact shift _ sieve
  exact (m.mul_left n).of_mul_right_right

/-- A coprime count attached by a full join preserves the unit condition. -/
theorem attach {h d b r : ℤ} (u : IsCoprime h d)
    (v : IsCoprime b r) (w : IsCoprime h b) :
    IsCoprime (h*b) (b*d+h*r) := by
  apply IsCoprime.mul_left
  · exact shift _ (w.mul_right u)
  · rw [add_comm]
    exact shift _ (w.symm.mul_right v)

/-- After final padding to p the residue is controlled by the old invariant. -/
theorem final_residue (h d e s : ℤ) :
    h*(2*(e+d*s)+h*s*(s+1))-varN h d e = (d+h*s)*(d+h*s+h) := by
  unfold varN
  ring

end Typical.Balanced

#print axioms Typical.Balanced.identity
#print axioms Typical.Balanced.shift
#print axioms Typical.Balanced.unit_twin
#print axioms Typical.Balanced.attach
#print axioms Typical.Balanced.final_residue
