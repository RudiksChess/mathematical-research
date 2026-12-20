import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Arithmetic of the independent choices in cube.md.
The word construction and the size bound on the interval of offsets are external. -/
namespace Typical.Cube

/-- A change at degree three before padding moves down to degree two under a lift. -/
def third (h d e f s t u : ℤ) : ℤ :=
  (d+s*h)+(e+s*d+t*h)+(f+s*e+t*d+u*h)

theorem difference (h d e f s t u δ : ℤ) :
    third h d e (f+δ) s t u - third h d e f s t u = δ := by
  unfold third
  ring

/-- Degree two of a joined pair. -/
def pair (h d e k c f : ℤ) := k*e + d*c + h*f

theorem two_changes (h d e k c f δ ε : ℤ) :
    pair h d (e+δ) k c (f+ε) - pair h d e k c f = k*δ+h*ε := by
  unfold pair
  ring

variable {ι : Type*} [Fintype ι]

def offset (base b : ℤ) (w : ι → ℤ) (j : ℤ) (x : ι → ℤ) :=
  base + j*b + ∑ i, x i * w i

/-- Distinct digits and an independent linear slope are recovered from the residue.
Each weight is visible modulo its own modulus and zero at the others. -/
theorem recover {p base b j k : ℤ} {w q x y : ι → ℤ}
    (nz : b ≠ 0)
    (sep : ∀ i, IsCoprime (q i) (w i))
    (silent : ∀ i l, l ≠ i → q i ∣ w l)
    (multiple : ∀ i, q i ∣ b)
    (small : ∀ i, (x i - y i).natAbs < (q i).natAbs)
    (width : (offset base b w j x - offset base b w k y).natAbs < p.natAbs)
    (eq : offset base b w j x % p = offset base b w k y % p) :
    x = y ∧ j = k := by
  classical
  have same := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)) width)
  have sums : (∑ i, (x i - y i) * w i) = (k - j)*b := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    unfold offset at same
    rw [show (∑ i, x i * w i) = (∑ i, y i * w i) + (k*b - j*b) by omega]
    omega
  have xy : x = y := by
    funext i
    have total : q i ∣ ∑ l, (x l - y l) * w l := by
      rw [sums]
      exact dvd_mul_of_dvd_right (multiple i) _
    have rest : q i ∣ ∑ l ∈ Finset.univ.erase i, (x l - y l) * w l := by
      apply Finset.dvd_sum
      intro l hl
      exact dvd_mul_of_dvd_right (silent i l (Finset.mem_erase.mp hl).1) _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at total
    have unit := (sep i).dvd_of_dvd_mul_right ((dvd_add_right rest).mp total)
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs unit (small i))
  subst y
  simp [offset] at same
  exact ⟨rfl, same.resolve_right nz⟩

end Typical.Cube

#print axioms Typical.Cube.difference
#print axioms Typical.Cube.two_changes
#print axioms Typical.Cube.recover
