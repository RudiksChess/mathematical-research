import WordForced
import WordUpperProper

/-! At capacity three, no positive piece containing at most three maximal
symbols can cross a gap below that maximum. This implies the exact convolution
even when the final run contains two more copies of the maximum. -/
namespace WordUpper
open GapSearch WordForced

variable {x : Nat} {A B T W : Word}

structure GapAt (x : Nat) (W : Word) : Prop where
  bounded : ∀ a ∈ W, a ≤ x
  lower : ∃ a ∈ W, a < x

theorem separated_zero (hp : x ∈ A) (ha : ∀ a ∈ A, a ≤ x)
    (hg : GapAt x W) (hc : (A++W).count x ≤ 3) :
    fertility 3 (A++W) = 0 := by
  by_contra! h
  have hm : ∀ a ∈ A++W, a ≤ x := by
    intro a hm
    exact (List.mem_append.mp hm).elim (ha a) (hg.bounded a)
  have hn := List.count_pos_iff.mpr (List.mem_append_left W hp)
  obtain ⟨U,hu,e⟩ := positive_run hm (by omega) (Nat.pos_of_ne_zero h)
  have eh : ∃ R : Word, A++W = U++R ∧ ∀ a ∈ R, a=x := by
    rcases e with e|e|e
    · exact ⟨_,e,by simp⟩
    · exact ⟨_,e,by simp⟩
    · exact ⟨_,e,by simp⟩
  obtain ⟨R,he,hr⟩ := eh
  have hlen : U.length < A.length := by
    by_contra! hle
    have ee := congrArg (List.take A.length) he
    rw [List.take_left,List.take_append_of_le_length hle] at ee
    rw [ee] at hp
    exact hu.no (List.mem_of_mem_take hp)
  have ee := congrArg (List.drop A.length) he
  rw [List.drop_left,List.drop_append,List.drop_eq_nil_of_le hlen.le,List.nil_append] at ee
  obtain ⟨a,ha',ha''⟩ := hg.lower
  rw [ee] at ha'
  have := hr a (List.mem_of_mem_drop ha')
  omega

def StartsLow (x : Nat) (W : Word) := ∃ a s, W = a::s ∧ a < x ∧ ∀ b ∈ W, b ≤ x

theorem StartsLow.ne (hg : StartsLow x W) : W ≠ [] := by
  obtain ⟨a,s,rfl,_⟩ := hg
  simp

theorem StartsLow.gap (hg : StartsLow x W) : GapAt x W := by
  obtain ⟨a,s,rfl,ha,h⟩ := hg
  exact ⟨h, a,by simp,ha⟩

theorem StartsLow.take (hg : StartsLow x W) (j : Nat) : GapAt x (W.take (j+1)) := by
  obtain ⟨a,s,rfl,ha,h⟩ := hg
  exact ⟨fun b hb => h b (List.mem_of_mem_take hb),a,by simp,ha⟩

private theorem count_take (j : Nat) (x : Nat) (w : Word) : (w.take j).count x ≤ w.count x := by
  have h := congrArg (List.count x) (List.take_append_drop j w)
  rw [List.count_append] at h
  omega

private theorem count_drop (j : Nat) (x : Nat) (w : Word) : (w.drop j).count x ≤ w.count x := by
  have h := congrArg (List.count x) (List.take_append_drop j w)
  rw [List.count_append] at h
  omega

private theorem sep_boundary (k : Nat) (ha : ∀ a ∈ A, a ≤ x) (hg : StartsLow x W)
    (hc : (A++[x]++W).count x ≤ 3) :
    cuts 3 (A ++ [x] ++ W) (k+1) = fertility 3 (A ++ [x]) * cuts 3 W k +
      ∑ i ∈ Finset.range A.length, fertility 3 ((A ++ [x]).take (i+1)) *
        cuts 3 ((A ++ [x]).drop (i+1) ++ W) k := by
  have hlen := List.length_pos_iff.mpr hg.ne
  rw [cut_sum,show (A ++ [x] ++ W).length-1 = A.length+1+(W.length-1) by
    simp only [List.length_append,List.length_cons,List.length_nil]; omega,Finset.sum_range_add]
  have hz : ∀ j ∈ Finset.range (W.length-1),
      fertility 3 ((A ++ [x] ++ W).take (A.length+1+j+1)) = 0 := by
    intro j _
    rw [show A.length+1+j+1 = (A ++ [x]).length+(j+1) by simp; omega,
      List.take_append]
    rw [List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
    apply separated_zero (x:=x) (by simp) _ (hg.take j)
    · rw [List.count_append] at hc ⊢
      have := count_take (j+1) x W
      omega
    · intro a h
      simp at h
      exact h.elim (ha a) (fun e => e.le)
  rw [Finset.sum_eq_zero (s:=Finset.range (W.length-1)) (fun i hi => by rw [hz i hi,zero_mul]),
    add_zero, Finset.sum_range_succ,add_comm]
  congr 1
  · rw [show A.length+1 = (A ++ [x]).length by simp,List.take_left,List.drop_left]
  · apply Finset.sum_congr rfl
    intro i hi
    have hh : i+1 ≤ (A ++ [x]).length := by simp; exact (Finset.mem_range.mp hi).le
    rw [List.take_append_of_le_length hh,List.drop_append_of_le_length hh]

theorem separated_general (k : Nat) (A : Word) (ha : ∀ a ∈ A, a ≤ x) (hg : StartsLow x W)
    (hc : (A++[x]++W).count x ≤ 3) :
    cuts 3 (A ++ [x] ++ W) k =
      ∑ j ∈ Finset.range k, cuts 3 (A ++ [x]) j * cuts 3 W (k-1-j) := by
  induction k generalizing A with
  | zero =>
    have hmax : ∀ a ∈ A++[x], a ≤ x := by
      intro a h
      simp at h
      exact h.elim (ha a) (fun e => e.le)
    rw [cuts,separated_zero (by simp) hmax hg.gap hc]; simp
  | succ k ih =>
    rw [sep_boundary k ha hg hc,Finset.sum_range_succ',add_comm (∑ j ∈ Finset.range k, _)]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,show cuts 3 (A++[x]) 0 = fertility 3 (A++[x]) by rfl]
    apply congrArg (fun v : ℕ => fertility 3 (A ++ [x]) * cuts 3 W k + v)
    calc
      _ = ∑ i ∈ Finset.range A.length, ∑ j ∈ Finset.range k,
          fertility 3 ((A ++ [x]).take (i+1)) *
          cuts 3 ((A ++ [x]).drop (i+1)) j * cuts 3 W (k-1-j) := by
        apply Finset.sum_congr rfl
        intro i hi
        have ha' : ∀ a ∈ A.drop (i+1), a ≤ x := fun a h => ha a (List.mem_of_mem_drop h)
        have hc' : (A.drop (i+1)++[x]++W).count x ≤ 3 := by
          simp only [List.count_append] at hc ⊢
          have := count_drop (i+1) x A
          omega
        rw [List.drop_append_of_le_length (Finset.mem_range.mp hi),ih _ ha' hc',Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (Nat.mul_assoc _ _ _).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [cut_sum,← Finset.sum_mul,show (A ++ [x]).length-1 = A.length by simp,
          show k-(j+1) = k-1-j by omega]


open WordOrders

theorem separated (k : Nat) (A : Word) (ha : ∀ a ∈ A, a ≤ x)
    (hb : B ≠ []) (hl : Below x B) (ht : ∀ t ∈ T, t=x) (hc : (A++[x]++(B++T)).count x ≤ 3) :
    cuts 3 (A ++ [x] ++ (B++T)) k =
      ∑ j ∈ Finset.range k, cuts 3 (A ++ [x]) j * cuts 3 (B++T) (k-1-j) := by
  refine separated_general k A ha ?_ hc
  cases B with
  | nil => contradiction
  | cons b bs =>
    refine ⟨b,bs++T,rfl,hl b (by simp),?_⟩
    intro a h
    exact (List.mem_append.mp h).elim (fun hm => (hl a hm).le) (fun hm => (ht a hm).le)

theorem separated_order {i j : Nat} (hA : First 3 (A ++ [x]) i) (hB : First 3 W j)
    (ha : ∀ a ∈ A, a ≤ x) (hg : StartsLow x W)
    (hc : (A++[x]++W).count x ≤ 3) :
    First 3 (A ++ [x] ++ W) (i+j+1) ∧
    cuts 3 (A ++ [x] ++ W) (i+j+1) = cuts 3 (A ++ [x]) i * cuts 3 W j := by
  have e : cuts 3 (A ++ [x] ++ W) (i+j+1) = cuts 3 (A ++ [x]) i * cuts 3 W j := by
    rw [separated_general _ A ha hg hc,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · rw [show i+j+1-1-i = j by omega]
    · intro r hr hne
      by_cases h : r < i
      · rw [hA.2 r h,zero_mul]
      · have := Finset.mem_range.mp hr
        rw [hB.2 _ (by omega),mul_zero]
  refine ⟨⟨by rw [e]; exact Nat.mul_pos hA.1 hB.1,?_⟩,e⟩
  intro d hd
  rw [separated_general _ A ha hg hc]
  apply Finset.sum_eq_zero
  intro r hr
  have := Finset.mem_range.mp hr
  by_cases h : r < i
  · rw [hA.2 r h,zero_mul]
  · rw [hB.2 _ (by omega),mul_zero]


end WordUpper
#print axioms WordUpper.separated_zero
#print axioms WordUpper.separated
#print axioms WordUpper.separated_order
