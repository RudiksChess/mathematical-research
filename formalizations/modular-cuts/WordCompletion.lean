import WordPrimeArithmetic
import WordLowerTight
import WordLowerUnit
import WordTortoiseExact

/-! The outer boundary at the repeated maximum of the completion.
Every strictly partial gap is blocked by the final maximum on the left.
For a whole crossing, the tortoise would require a preimage of the gap,
while the other two channels would require a longer terminal run. -/
namespace WordCompletion
open GapSearch WordLower WordOrders WordUpper WordTortoise

variable {x m : Nat} {A B : Word}

private theorem blocked (hm : m=1 ∨ m=2 ∨ m=3) (ha : ∀ y ∈ A, y ≤ x)
    (hb : B ≠ []) (hl : Below x B) (hz : fertility 1 B = 0)
    (hc : (A++[x]++(B++[x])).count x ≤ 3) :
    fertility m (A++[x]++(B++[x])) = 0 := by
  rcases hm with rfl|rfl|rfl
  · rw [← List.append_assoc,WordTortoise.fertility_separated ha hl,hz,mul_zero]
  · by_contra! h
    obtain ⟨i,hi,_⟩ := first_exists 2 (A++[x]) (by simp)
    have := (WordMiddle.crossing (b:=1) ha hb hl (by decide) (by decide)
      hc hi (Nat.pos_of_ne_zero h)).1
    omega
  · apply separated_zero (x:=x) (by simp) _ (WordPrime.starts hb hl 1).gap hc
    intro a h
    simp at h
    exact h.elim (ha a) (fun e => e.le)

private theorem boundary (m k : Nat) (hl : Below x B) :
    cuts m (A ++ [x] ++ (B++[x])) (k+1) =
      fertility m (A ++ [x]) * cuts m (B++[x]) k +
      ∑ i ∈ Finset.range A.length, fertility m ((A ++ [x]).take (i+1)) *
        cuts m ((A ++ [x]).drop (i+1) ++ (B++[x])) k := by
  rw [WordForced.cut_sum,show (A ++ [x] ++ (B++[x])).length-1 = A.length+1+B.length by
    simp only [List.length_append,List.length_cons,List.length_nil]; omega,Finset.sum_range_add]
  have hz : ∀ j ∈ Finset.range B.length,
      fertility m ((A ++ [x] ++ (B++[x])).take (A.length+1+j+1)) = 0 := by
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [show A.length+1+j+1 = (A ++ [x]).length+(j+1) by simp; omega,
      List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
      List.take_append_of_le_length (by omega : j+1 ≤ B.length)]
    apply WordForced.blocked m (x:=x) (by simp)
    · apply List.ne_nil_of_length_pos
      rw [List.length_take]; omega
    · exact fun b he => hl b (List.mem_of_mem_take he)
  rw [Finset.sum_eq_zero (s:=Finset.range B.length) (fun i hi => by rw [hz i hi,zero_mul]),
    add_zero, Finset.sum_range_succ,add_comm]
  congr 1
  · rw [show A.length+1 = (A ++ [x]).length by simp,List.take_left,List.drop_left]
  · apply Finset.sum_congr rfl
    intro i hi
    have hh : i+1 ≤ (A ++ [x]).length := by simp; exact (Finset.mem_range.mp hi).le
    rw [List.take_append_of_le_length hh,List.drop_append_of_le_length hh]


theorem barrier (k : Nat) (hm : m=1 ∨ m=2 ∨ m=3) (ha : ∀ y ∈ A, y ≤ x)
    (hb : B ≠ []) (hl : Below x B) (hz : fertility 1 B = 0)
    (hc : (A++[x]++(B++[x])).count x ≤ 3) :
    cuts m (A++[x]++(B++[x])) k =
      ∑ j ∈ Finset.range k, cuts m (A++[x]) j * cuts m (B++[x]) (k-1-j) := by
  induction k generalizing A with
  | zero => rw [cuts,blocked hm ha hb hl hz hc]; simp
  | succ k ih =>
    rw [boundary m k hl,Finset.sum_range_succ',add_comm (∑ j ∈ Finset.range k, _)]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,show cuts m (A++[x]) 0 = fertility m (A++[x]) by rfl]
    apply congrArg (fun v : ℕ => fertility m (A ++ [x]) * cuts m (B++[x]) k + v)
    calc
      _ = ∑ i ∈ Finset.range A.length, ∑ j ∈ Finset.range k,
          fertility m ((A ++ [x]).take (i+1)) *
          cuts m ((A ++ [x]).drop (i+1)) j * cuts m (B++[x]) (k-1-j) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hc' : (A.drop (i+1)++[x]++(B++[x])).count x ≤ 3 := by
          have he := congrArg (List.count x) (List.take_append_drop (i+1) A)
          simp only [List.count_append] at he hc ⊢
          omega
        rw [List.drop_append_of_le_length (Finset.mem_range.mp hi),
          ih (fun a h => ha a (List.mem_of_mem_drop h)) hc',Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (Nat.mul_assoc _ _ _).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [WordForced.cut_sum,← Finset.sum_mul,show (A ++ [x]).length-1 = A.length by simp,
          show k-(j+1) = k-1-j by omega]

theorem tight_below (a : Packed) :
    Below (a.n+1) (tight (leftLabels a) ++ tight (rightLabels a)) := by
  intro y hy
  rcases List.mem_append.mp hy with h|h
  · have he := (tight_perm _).mem_iff.mp h
    simp only [leftLabels,List.mem_append,List.mem_singleton] at he
    rcases he with (h|h)|e
    · exact Nat.lt_succ_of_lt (label_lt h)
    · exact Nat.lt_succ_of_lt (label_lt (List.mem_of_mem_drop h))
    · omega
  · exact Nat.lt_succ_of_lt (right_below a y h)

theorem forced (a : Packed) (ha : (labels a 2).length%2=1) (m : ℕ)
    (hm : m=1 ∨ m=2 ∨ m=3) :
    let P := (wrap (wrap a)).w
    let R := tight (leftLabels a) ++ tight (rightLabels a) ++ [a.n+1]
    cuts m (P++R) = WordTortoise.prev (WordTortoise.convolution (cuts m P) (cuts m R)) := by
  let x := a.n+1
  let A := [x] ++ (wrap a).w
  let B := tight (leftLabels a) ++ tight (rightLabels a)
  have hm' : ∀ y ∈ A, y ≤ x := by
    intro y hy
    rcases List.mem_append.mp hy with he|he
    · exact (List.mem_singleton.mp he).le
    · exact ((wrap a).lt y he).le
  have hb : B ≠ [] := by simp [B,right_ne a ha]
  have hl : Below x B := tight_below a
  have hu : Below x (wrap a).w := (wrap a).lt
  have hc : (A++[x]++(B++[x])).count x ≤ 3 := by
    simp [A,List.count_eq_zero.mpr hl.no,List.count_eq_zero.mpr hu.no]
  change cuts m (A++[x]++(B++[x])) = prev (convolution (cuts m (A++[x])) (cuts m (B++[x])))
  funext k
  rw [barrier k hm hm' hb hl (tight_zero a ha 1) hc]
  cases k with
  | zero => simp [prev]
  | succ k => rw [prev,convolution,Nat.add_sub_cancel]

end WordCompletion
#print axioms WordCompletion.barrier
#print axioms WordCompletion.forced
