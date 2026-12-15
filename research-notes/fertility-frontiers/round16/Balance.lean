import Std

/-! Integer inequalities for the moment scales, in logarithmic coordinates.
    Each row has cost c(v), and its line at scale w has height w*v - c(v). -/
namespace Balance

def best (c : Nat → Int) (w : Int) (K J : Nat) : Prop :=
  J ≤ K ∧ ∀ v ≤ K, w * (v : Int) - c v ≤ w * (J : Int) - c J

theorem row_max (c : Nat → Int) (w : Int) (K J : Nat) (bound : J ≤ K)
    (lo : ∀ j < J, c (j+1) - c j ≤ w)
    (hi : ∀ j, J ≤ j → j < K → w ≤ c (j+1) - c j) : best c w K J := by
  refine ⟨bound, ?_⟩
  have left : ∀ j ≤ J, ∀ v ≤ j,
      w * (v : Int) - c v ≤ w * (j : Int) - c j := by
    intro j
    induction j with
    | zero =>
      intro _ v hv
      have : v = 0 := by omega
      subst v
      exact Int.le_refl _
    | succ j ih =>
      intro hj v hv
      by_cases h : v = j+1
      · subst v; exact Int.le_refl _
      have a := ih (by omega) v (by omega)
      have b := lo j (by omega)
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
  intro v
  induction v with
  | zero => exact fun _ => left J (by omega) 0 (by omega)
  | succ v ih =>
    intro hv
    by_cases h : v+1 ≤ J
    · exact left J (by omega) (v+1) h
    have a := ih (by omega)
    have b := hi v (by omega) (by omega)
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    omega

theorem past (c : Nat → Int) (T W : Int) (K I J v : Nat)
    (bt : best c T K I) (bw : best c W K J) (sc : T ≤ W) (row : J ≤ v) :
    (T-W) * (v : Int) + (W * (J : Int) - c J) ≤ T * (I : Int) - c I := by
  have h := bt.2 J bw.1
  have m := Int.mul_le_mul_of_nonpos_left (show T-W ≤ 0 by omega)
    (show (J : Int) ≤ v by omega)
  rw [Int.sub_mul] at m
  rw [Int.sub_mul] at m
  rw [Int.sub_mul]
  omega

theorem future (c : Nat → Int) (T W : Int) (K I J v : Nat)
    (bt : best c T K I) (bw : best c W K J) (sc : W ≤ T) (row : v ≤ J) :
    (T-W) * (v : Int) + (W * (J : Int) - c J) ≤ T * (I : Int) - c I := by
  have h := bt.2 J bw.1
  have m := Int.mul_le_mul_of_nonneg_left (show (v : Int) ≤ J by omega)
    (show 0 ≤ T-W by omega)
  rw [Int.sub_mul, Int.sub_mul] at m
  rw [Int.sub_mul]
  omega

/-- The weak-column contribution can be moved to the left of the estimate. -/
theorem absorb (strong weak source loss gap : Int) (a : 0 ≤ loss)
    (b : loss < gap)
    (h₁ : strong ≤ max source weak + loss)
    (h₂ : weak ≤ max source (max strong weak) - gap) :
    max source (max strong weak) ≤ source + loss := by
  omega

/-- Gain used for the signed comparison before summing reciprocals. -/
theorem gain (K p k w x r u err : Int)
    (h : u ≤ err + k * w + x + r - (K-p)*w) :
    (K-k)*w - x - r + u - err ≤ p*w := by
  rw [Int.sub_mul] at h
  rw [Int.sub_mul]
  omega

#print axioms row_max
#print axioms past
#print axioms future
#print axioms absorb
#print axioms gain

end Balance
