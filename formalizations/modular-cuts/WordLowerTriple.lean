import WordLowerStretch
import WordDouble

/-! The third copy at capacity three has one correction from the
single-maximum record. The additive identity avoids natural subtraction. -/
namespace WordLower
open WordDouble GapSearch WordTortoise WordUpper WordOrders WordForced

variable {U : Word} {x : ℕ}

private theorem third_constant (hu : Below x U) :
    cuts 3 (U++[x]++[x]++[x]) 0 + cuts 3 (U++[x]) 0 =
      tri (cuts 3 (U++[x]++[x])) 0 := by
  rw [pair hu (Or.inr rfl)]
  by_cases h : U = []
  · subst U
    have e : cuts 3 [x] 1 = 0 := vanishes _ _ _ (by simp) (by simp)
    have f : cuts 3 [x] 2 = 0 := vanishes _ _ _ (by simp) (by simp)
    have g : cuts 3 [x] 0 = 1 := WordOrders.singleton _ _
    have t : cuts 3 [x,x,x] 0 = 1 := by
      change fertility 3 ([] ++ [x,x,x]) = _
      rw [hare_fibre (by simp [Below]),WordSlots.slots4,WordSlots.empty_step,
        WordSlots.slots3,WordSlots.empty_step,WordSlots.slots2,WordSlots.empty_step,
        WordFibres.card_fibre]
      rfl
    simp only [List.nil_append,List.cons_append,tri,prev,e,f,g,t]
  have he : cuts 3 (U++[x]++[x]++[x]) 0 =
      4*cuts 3 U 0 + 6*cuts 3 U 1 + 4*cuts 3 U 2 + cuts 3 U 3 := by
    rw [List.append_assoc,List.append_assoc]
    exact triple_formula hu h
  rw [he]
  simp only [tri,prev,fresh_exact hu h (m:=3) (by decide),boost]
  ring

private theorem tri_sum (w : Word) (x k : ℕ) :
    tri (cuts 3 w) (k+1) =
      (∑ i ∈ Finset.range (w.length-1),
        fertility 3 (w.take (i+1)) * tri (cuts 3 (w.drop (i+1))) k) +
        fertility 3 w * cuts 3 [x] k := by
  simp only [tri,mul_add,Finset.sum_add_distrib]
  rw [Nat.add_assoc _ _ (fertility 3 w * _),prev_sum,← cut_sum,← cut_sum]
  rfl

theorem third_record (hu : Below x U) (k : ℕ) :
    cuts 3 (U++[x]++[x]++[x]) k + cuts 3 (U++[x]) k =
      tri (cuts 3 (U++[x]++[x])) k := by
  induction k generalizing U with
  | zero => exact third_constant hu
  | succ k ih =>
    let W := U++[x]
    have h : W ≠ [] := by simp [W]
    change cuts 3 (W++[x]++[x]) (k+1) + cuts 3 W (k+1) = tri (cuts 3 (W++[x])) (k+1)
    rw [snoc_sum (w:=W++[x]) (by simp),cut_sum 3 W,tri_sum _ x,
      List.length_append,List.length_singleton,Nat.add_sub_cancel,
      show W.length = U.length+1 by simp [W], Nat.add_sub_cancel,
      Finset.sum_range_succ,Finset.sum_range_succ]
    have he (i : ℕ) (hi : i ∈ Finset.range U.length) :
        fertility 3 ((W++[x]).take (i+1)) * tri (cuts 3 ((W++[x]).drop (i+1))) k =
        fertility 3 ((W++[x]).take (i+1)) * cuts 3 ((W++[x]).drop (i+1)++[x]) k +
        fertility 3 (W.take (i+1)) * cuts 3 (W.drop (i+1)) k := by
      have hl := Finset.mem_range.mp hi
      have hw : i+1 ≤ W.length := by simp [W]; omega
      rw [List.take_append_of_le_length hw,List.drop_append_of_le_length hw,← Nat.mul_add]
      unfold W
      rw [List.drop_append_of_le_length hl,ih (fun a ha => hu a (List.mem_of_mem_drop ha))]
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,
      show U.length+1 = W.length by simp [W],List.drop_left]
    have hl : cuts 3 ([x]++[x]) = tri (cuts 3 [x]) :=
      pair (w:=[]) (by simp [Below]) (by decide)
    rw [hl]
    omega

end WordLower
#print axioms WordLower.third_record
