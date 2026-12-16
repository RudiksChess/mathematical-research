import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic all-pairs bound used in the discrete projection proof. -/
namespace Typical
open Finset

theorem weight_bound (s : Finset ℕ) (w a : ℕ → ℝ) (t : ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ w i)
    (light : ∀ i ∈ s, 2 * w i ≤ ∑ j ∈ s, w j)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t ≤ a i + a j) :
    t * (∑ j ∈ s, w j) ≤ 2 * ∑ j ∈ s, w j * a j := by
  by_cases h : ∀ i ∈ s, t ≤ 2*a i
  · rw [mul_sum,mul_sum]
    exact sum_le_sum fun i hi => by
      nlinarith [mul_le_mul_of_nonneg_left (h i hi) (nonneg i hi)]
  push Not at h
  obtain ⟨i,hi,small⟩ := h
  have hrest : w i ≤ ∑ j ∈ s.erase i, w j := by
    have h₁ := light i hi
    rw [← add_sum_erase s w hi] at h₁
    linarith
  have others : (t-a i)*(∑ j ∈ s.erase i, w j) ≤ ∑ j ∈ s.erase i, w j*a j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have le := pairs i hi j hj ne.symm
    nlinarith [mul_le_mul_of_nonneg_left le (nonneg j hj)]
  rw [← add_sum_erase s w hi, ← add_sum_erase s (fun j => w j * a j) hi]
  nlinarith [mul_le_mul_of_nonneg_left hrest (show 0 ≤ t-2*a i by linarith)]

theorem all_pairs (k : ℕ) (hk : 3 ≤ k) (a : ℕ → ℝ) (t : ℝ)
    (pairs : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → t ≤ a i + a j) :
    t * k * (k+1) ≤ 4 * ∑ i ∈ range (k+1), (i:ℝ)*a i := by
  have mass : (∑ j ∈ range (k+1), (j:ℝ)) * 2 = ((k:ℝ)+1)*k := by
    have h := sum_range_id_mul_two (k+1)
    rw [Nat.add_sub_cancel] at h
    rw [← Nat.cast_sum]
    exact_mod_cast h
  have light : ∀ i ∈ range (k+1), 2 * (i:ℝ) ≤ ∑ j ∈ range (k+1), (j:ℝ) := by
    intro i hi
    have lo : (3:ℝ) ≤ k := by exact_mod_cast hk
    have bound : (i:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
    nlinarith
  have h := weight_bound (range (k+1)) (fun j => (j:ℝ)) a t
    (fun j _ => Nat.cast_nonneg j) light
    (fun i hi j hj => pairs i (Nat.le_of_lt_succ (mem_range.mp hi))
      j (Nat.le_of_lt_succ (mem_range.mp hj)))
  nlinarith [congrArg (fun x => t*x) mass]

end Typical

#print axioms Typical.weight_bound
#print axioms Typical.all_pairs
