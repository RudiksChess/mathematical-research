import WordRawCross
import WordMiddleCross
import WordTortoiseExact

/-! The first middle coefficient of the separated-pair construction.
Splits before, at and after the first maximum are counted separately. -/
namespace WordMiddle
open GapSearch WordUpper WordOrders WordForced WordSlots
variable {A B : Word} {x : ℕ}

private theorem after_first (ha : Below x A) (hb : Below x B) (hbn : B ≠ [])
    (j : ℕ) (hj : j < B.length+1) :
    fertility 2 (A++[x]++(B++[x,x]).take (j+1)) = 0 := by
  by_cases h : j+1 ≤ B.length
  · rw [List.take_append_of_le_length h]
    apply blocked 2 (x:=x) (by simp)
    · apply List.ne_nil_of_length_pos
      rw [List.length_take]; omega
    · exact fun y hy => hb y (List.mem_of_mem_take hy)
  · rw [List.take_append,List.take_of_length_le (by omega),
      show j+1-B.length = 1 by omega]
    have hn : A++[x] ≠ [] := by simp
    obtain ⟨m,hm,_⟩ := first_exists 2 _ hn
    have hc : (A++[x]++(B++List.replicate 1 x)).count x ≤ 3 := by
      simp [List.count_eq_zero.mpr ha.no,List.count_eq_zero.mpr hb.no]
    by_contra! he
    have := crossing (fun _ h => (ha _ h).le) hbn hb (by decide) (by decide) hc hm
      (Nat.pos_of_ne_zero he)
    omega

theorem separated_linear (ha : Below x A) (hb : Below x B) (han : A≠[]) (hbn : B≠[]) :
    cuts 2 (A ++ [x] ++ (B ++ [x,x])) 1 =
      fertility 2 (A ++ [x]) * fertility 2 (B ++ [x,x]) +
      (cuts 2 A 0 + 3*cuts 2 A 1 + 3*cuts 2 A 2 + cuts 2 A 3) * fertility 2 B := by
  let W := A ++ [x] ++ (B ++ [x,x])
  let f := fun i => fertility 2 (W.take (i+1)) * cuts 2 (W.drop (i+1)) 0
  have he : cuts 2 W 1 = ∑ i ∈ Finset.range (W.length-1), f i := cut_sum _ _ 0
  have hl := List.length_pos_iff.mpr han
  have pre : (∑ i ∈ Finset.range (A.length-1), f i) =
      (3*cuts 2 A 1 + 3*cuts 2 A 2 + cuts 2 A 3)*fertility 2 B := by
    rw [cut_sum 2 A 0,cut_sum 2 A 1,cut_sum 2 A 2,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hi1 : i+1 ≤ A.length := by omega
    have hi2 : i+1 ≤ (A++[x]).length := by simp; omega
    have hd : Below x (A.drop (i+1)) := fun y hy => ha y (List.mem_of_mem_drop hy)
    have hn : A.drop (i+1) ≠ [] := by rw [ne_eq,List.drop_eq_nil_iff]; omega
    unfold f W
    rw [List.take_append_of_le_length hi2,List.take_append_of_le_length hi1,
      List.drop_append_of_le_length hi2,List.drop_append_of_le_length hi1,cuts,
      separated_count hd hb,card_slots3 _ _ hn]
    ring
  have atA : f (A.length-1) = cuts 2 A 0 * fertility 2 B := by
    unfold f W
    rw [Nat.sub_add_cancel hl,List.append_assoc A [x],List.take_left,List.drop_left,cuts,cuts]
    have e := separated_count (A:=[]) (x:=x) (by simp [Below]) hb
    rw [slots3,empty_step,slots2,empty_step,WordFibres.card_fibre,
      show fertility 2 [] = 1 by rfl,one_mul,List.nil_append] at e
    rw [e]
  have atX : f A.length = fertility 2 (A++[x])*fertility 2 (B++[x,x]) := by
    unfold f W
    rw [show A.length+1 = (A++[x]).length by simp,List.take_left,List.drop_left,cuts]
  have tail : ∀ j ∈ Finset.range (B.length+1), f (A.length+1+j) = 0 := by
    intro j hj
    unfold f W
    rw [show A.length+1+j+1 = (A++[x]).length+(j+1) by simp; omega,List.take_append,
      List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
      after_first ha hb hbn j (Finset.mem_range.mp hj),zero_mul]
  have hp : (∑ i ∈ Finset.range A.length, f i) =
      (∑ i ∈ Finset.range (A.length-1), f i) + f (A.length-1) := by
    rw [← Finset.sum_range_succ,Nat.sub_add_cancel hl]
  rw [he,show W.length-1 = (A.length+1)+(B.length+1) by simp [W]; omega,
    Finset.sum_range_add,Finset.sum_eq_zero tail,Finset.sum_range_succ,hp,pre,atA,atX]
  ring
end WordMiddle
#print axioms WordMiddle.separated_linear
