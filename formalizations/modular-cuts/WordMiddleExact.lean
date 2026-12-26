import WordRawCross
import WordTortoiseExact

/-! All middle cut coefficients for a separated largest letter.
Cuts with a split after the earlier maximum give an ordinary product.
The crossing contribution is a one-step shift of the left record. -/
namespace WordMiddle
open GapSearch WordUpper WordOrders WordForced WordSlots WordTortoise

variable {A B Y D : Word} {x b : ℕ}

private theorem no_single (ha : ∀ a ∈ A, a ≤ x) (hn : B ≠ []) (hb : Below x B)
    (hc : (A++[x]++(B++[x])).count x ≤ 3) :
    fertility 2 (A++[x]++(B++[x])) = 0 := by
  by_contra! hh
  obtain ⟨m,hm,_⟩ := first_exists 2 (A++[x]) (by simp)
  have := crossing (b:=1) ha hn hb (by decide) (by decide) hc hm (Nat.pos_of_ne_zero hh)
  omega

private theorem joined_slots (ha : Below x A) :
    (slots3 2 A).card = cuts 2 (A++[x]) 0 + cuts 2 (A++[x]) 1 := by
  by_cases hn : A = []
  · subst A
    rw [slots3,empty_step,slots2,empty_step,WordFibres.card_fibre,
      show fertility 2 [] = 1 by rfl,List.nil_append,
      vanishes 2 1 [x] (by simp) (by simp),Nat.add_zero]
    exact (WordOrders.singleton 2 x).symm
  rw [card_slots3 _ _ hn, fresh_exact ha hn (by decide : 2=1 ∨ 2=2 ∨ 2=3) 0,
    fresh_exact ha hn (by decide : 2=1 ∨ 2=2 ∨ 2=3) 1]
  simp only [WordLower.boost]
  ring

private theorem separated_zero_mid (ha : ∀ a ∈ A, a ≤ x) (hn : B ≠ []) (hb : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3) :
    fertility 2 (A++[x]++(B++List.replicate b x)) =
      (if b=2 then fertility 2 B else 0) * (cuts 2 (A++[x]) 0 + cuts 2 (A++[x]) 1) := by
  rcases (show b=1 ∨ b=2 by omega) with rfl|rfl
  · simpa only [if_neg (by decide : 1≠2),zero_mul] using no_single ha hn hb hc
  · have ha' : Below x A := by
      intro a h
      have := ha a h
      have he : a ≠ x := by
        rintro rfl
        have := List.count_pos_iff.mpr h
        simp [List.count_append] at hc
        omega
      omega
    change fertility 2 (A ++ [x] ++ (B ++ [x,x])) = _
    rw [separated_count ha' hb,joined_slots ha',if_pos rfl,Nat.mul_comm]

private theorem no_partial (ha : ∀ a ∈ A, a ≤ x) (hn : B ≠ []) (hb : Below x B)
    (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (j : ℕ) (hj : j < (B++List.replicate b x).length-1) :
    fertility 2 (A++[x]++(B++List.replicate b x).take (j+1)) = 0 := by
  by_cases he : j+1 ≤ B.length
  · rw [List.take_append_of_le_length he]
    apply blocked 2 (x:=x) (by simp)
    · apply List.ne_nil_of_length_pos
      rw [List.length_take]; omega
    · exact fun a h => hb a (List.mem_of_mem_take h)
  rw [List.length_append,List.length_replicate] at hj
  have h2 : b=2 := by omega
  subst b
  rw [List.take_append,List.take_of_length_le (by omega),show j+1-B.length = 1 by omega]
  apply no_single ha hn hb
  simp [List.count_append] at hc ⊢
  omega

private theorem split_sum (k : ℕ)
    (hz : ∀ j < D.length-1, fertility 2 (Y ++ D.take (j+1)) = 0)
    (hy : Y ≠ []) (hd : D ≠ []) :
    cuts 2 (Y++D) (k+1) = fertility 2 Y * cuts 2 D k +
      ∑ i ∈ Finset.range (Y.length-1), fertility 2 (Y.take (i+1)) *
        cuts 2 (Y.drop (i+1) ++ D) k := by
  have ly := List.length_pos_iff.mpr hy
  have ld := List.length_pos_iff.mpr hd
  rw [cut_sum,List.length_append,show Y.length+D.length-1 = Y.length+(D.length-1) by omega,
    Finset.sum_range_add]
  have ht : ∀ j ∈ Finset.range (D.length-1),
      fertility 2 ((Y++D).take (Y.length+j+1)) = 0 := by
    intro j hj
    rw [List.take_append,List.take_of_length_le (by omega),show Y.length+j+1-Y.length=j+1 by omega]
    exact hz j (Finset.mem_range.mp hj)
  rw [Finset.sum_eq_zero (s:=Finset.range (D.length-1)) (fun i hi => by rw [ht i hi,zero_mul]),
    add_zero,show Finset.range Y.length = Finset.range (Y.length-1+1) by rw [Nat.sub_add_cancel ly],
    Finset.sum_range_succ,add_comm,Nat.sub_add_cancel ly,List.take_left,List.drop_left]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have he : i+1 ≤ Y.length := by have := Finset.mem_range.mp hi; omega
  rw [List.take_append_of_le_length he,List.drop_append_of_le_length he]

private theorem conv_range (f g : ℕ → ℕ) (k : ℕ) :
    prev (convolution f g) k = ∑ j ∈ Finset.range k, f j * g (k-1-j) := by
  cases k <;> simp [prev,convolution]

private theorem conv_step (Y D : Word) (k : ℕ) :
    prev (convolution (cuts 2 Y) (cuts 2 D)) (k+1) =
      fertility 2 Y * cuts 2 D k +
      ∑ i ∈ Finset.range (Y.length-1), fertility 2 (Y.take (i+1)) *
        prev (convolution (cuts 2 (Y.drop (i+1))) (cuts 2 D)) k := by
  simp only [conv_range,Finset.mul_sum]
  rw [Finset.sum_range_succ',add_comm (∑ j ∈ Finset.range k, _)]
  simp only [Nat.add_sub_cancel,Nat.sub_zero,show cuts 2 Y 0 = fertility 2 Y by rfl]
  congr 1
  rw [Finset.sum_comm (s:=Finset.range (Y.length-1))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cut_sum,Finset.sum_mul,show k-(j+1)=k-1-j by omega]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.mul_assoc _ _ _

private def splice (c : ℕ) (Y D : Word) (k : ℕ) :=
  prev (convolution (cuts 2 Y) (cuts 2 D)) k + c * (cuts 2 Y k + cuts 2 Y (k+1))

private theorem splice_step (c : ℕ) (Y D : Word) (k : ℕ) :
    splice c Y D (k+1) = fertility 2 Y * cuts 2 D k +
      ∑ i ∈ Finset.range (Y.length-1), fertility 2 (Y.take (i+1)) *
        splice c (Y.drop (i+1)) D k := by
  rw [splice,conv_step,Nat.add_assoc]
  congr 1
  rw [cut_sum 2 Y k,cut_sum 2 Y (k+1),← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold splice
  ring

private theorem separated_aux (ha : ∀ a ∈ A, a ≤ x) (hn : B ≠ []) (hb : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (k : ℕ) :
    cuts 2 (A++[x]++(B++List.replicate b x)) k =
      splice (if b=2 then fertility 2 B else 0) (A++[x]) (B++List.replicate b x) k := by
  induction k generalizing A with
  | zero =>
    rw [splice,prev,zero_add,cuts]
    exact separated_zero_mid ha hn hb hlo hi hc
  | succ k ih =>
    rw [split_sum k (no_partial ha hn hb hi hc) (by simp) (by simp [hn]),splice_step]
    congr 1
    apply Finset.sum_congr rfl
    intro i h
    have hl := Finset.mem_range.mp h
    rw [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hl
    rw [List.drop_append_of_le_length hl]
    have hc' : (A.drop (i+1)++[x]++(B++List.replicate b x)).count x ≤ 3 := by
      have e := congrArg (List.count x) (List.take_append_drop (i+1) A)
      rw [List.count_append] at e
      simp only [List.count_append] at hc ⊢
      omega
    rw [ih (fun a h => ha a (List.mem_of_mem_drop h)) hc']

theorem separated_exact (ha : ∀ a ∈ A, a ≤ x) (hn : B ≠ []) (hb : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hc : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (k : ℕ) :
    cuts 2 (A++[x]++(B++List.replicate b x)) k =
      prev (convolution (cuts 2 (A++[x])) (cuts 2 (B++List.replicate b x))) k +
      (if b=2 then fertility 2 B * (cuts 2 (A++[x]) k + cuts 2 (A++[x]) (k+1)) else 0) := by
  rw [separated_aux ha hn hb hlo hi hc,splice]
  split <;> simp

end WordMiddle
#print axioms WordMiddle.separated_exact
