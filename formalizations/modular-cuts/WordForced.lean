import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import WordOrders
import WordSlots
import WordPositive
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! At the last maximum the cut is forced if any smaller letters follow.
The resulting convolution applies to the actual stack rule at every capacity. -/
namespace WordForced
open GapSearch WordFibres WordPositive
variable {m x k : Nat} {s w A B : Word}

theorem push (m a : Nat) (hs : s.Pairwise (· ≤ ·)) :
    (feed m a s).2.Pairwise (· ≤ ·) ∧ a ∈ (feed m a s).2 ∧
      ∀ b ∈ (feed m a s).1, b ≤ a := by
  induction s with
  | nil => simp [feed]
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.pairwise_cons.mp hs
    rw [feed]
    split
    · rename_i h
      obtain ⟨hx,ha,hy⟩ := ih ht
      refine ⟨hx,ha,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hh
      · omega
      · exact hy c hh
    · rename_i h
      have hab : a ≤ b := by omega
      refine ⟨List.pairwise_cons.mpr ⟨?_,hs⟩,by simp,by simp⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hh
      · exact hab
      · exact hab.trans (hb c hh)

def Ends (v : Word) := ∃ a : Nat, ∃ p : Word, v = p ++ [a] ∧ ∀ b ∈ v, b ≤ a

theorem snoc (hw : w ≠ []) : ∃ p : Word, ∃ a : Nat, w = p ++ [a] :=
  ⟨w.dropLast,w.getLast hw,(List.dropLast_append_getLast hw).symm⟩

theorem last_max (m : Nat) (hs : s.Pairwise (· ≤ ·)) (hw : s ≠ [] ∨ w ≠ []) :
    Ends (drain m s w) := by
  induction w generalizing s with
  | nil =>
    rw [drain]
    obtain ⟨p,a,h⟩ := snoc (hw.resolve_right (not_not.mpr rfl))
    subst s
    refine ⟨a,p,rfl,?_⟩
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact (List.pairwise_append.mp hs).2.2 b h a (by simp)
    · simp at h; omega
  | cons a w ih =>
    obtain ⟨ho,ha,hb⟩ := push m a hs
    have hn : (feed m a s).2 ≠ [] := by intro e; rw [e] at ha; contradiction
    obtain ⟨x,p,he,hx⟩ := ih ho (.inl hn)
    rw [drain]
    refine ⟨x,(feed m a s).1 ++ p,by rw [he,List.append_assoc],?_⟩
    intro b h
    rcases List.mem_append.mp h with h|h
    · exact (hb b h).trans (hx a ((drain_perm m _ w).mem_iff.mpr (List.mem_append_left _ ha)))
    · exact hx b h

theorem blocked (m : Nat) (ha : x ∈ A) (hb : B ≠ []) (hl : ∀ b ∈ B, b < x) :
    fertility m (A ++ B) = 0 := by
  by_contra! h
  obtain ⟨y,hy⟩ := (positive_fertility m _).mp (Nat.pos_of_ne_zero h)
  have hn : y ≠ [] := by
    intro he
    have hm := List.mem_append_left B ha
    rw [← hy,he,drain] at hm
    contradiction
  have he := last_max m (s:=[]) (w:=y) (by simp) (.inr hn)
  rw [hy] at he
  obtain ⟨a,p,he,hle⟩ := he
  obtain ⟨q,b,eq⟩ := snoc hb
  subst B
  rw [← List.append_assoc] at he
  have e : b = a := by simpa using congrArg List.getLast? he
  have := hle x (List.mem_append_left _ ha)
  have := hl b (by simp)
  omega

theorem cut_sum (m : Nat) (A : Word) (k : Nat) :
    cuts m A (k+1) = ∑ i ∈ Finset.range (A.length-1),
      fertility m (A.take (i+1)) * cuts m (A.drop (i+1)) k := by
  rw [cuts,show Finset.range (A.length-1) = (List.range (A.length-1)).toFinset by ext i; simp,
    List.sum_toFinset _ List.nodup_range]

theorem at_boundary (m k : Nat) (hb : B ≠ []) (hl : ∀ b ∈ B, b < x) :
    cuts m (A ++ [x] ++ B) (k+1) = fertility m (A ++ [x]) * cuts m B k +
      ∑ i ∈ Finset.range A.length, fertility m ((A ++ [x]).take (i+1)) *
        cuts m ((A ++ [x]).drop (i+1) ++ B) k := by
  have hlen := List.length_pos_iff.mpr hb
  rw [cut_sum,show (A ++ [x] ++ B).length-1 = A.length+1+(B.length-1) by
    simp only [List.length_append,List.length_cons,List.length_nil]; omega,Finset.sum_range_add]
  have hz : ∀ j ∈ Finset.range (B.length-1),
      fertility m ((A ++ [x] ++ B).take (A.length+1+j+1)) = 0 := by
    intro j _
    rw [show A.length+1+j+1 = (A ++ [x]).length+(j+1) by simp; omega,
      List.take_append]
    rw [List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
    apply blocked m (x:=x) (by simp)
    · apply List.ne_nil_of_length_pos
      rw [List.length_take]; omega
    · exact fun b h => hl b (List.mem_of_mem_take h)
  rw [Finset.sum_eq_zero (s:=Finset.range (B.length-1)) (fun i hi => by rw [hz i hi,zero_mul]),
    add_zero, Finset.sum_range_succ,add_comm]
  congr 1
  · rw [show A.length+1 = (A ++ [x]).length by simp,List.take_left,List.drop_left]
  · apply Finset.sum_congr rfl
    intro i hi
    have hh : i+1 ≤ (A ++ [x]).length := by simp; exact (Finset.mem_range.mp hi).le
    rw [List.take_append_of_le_length hh,List.drop_append_of_le_length hh]

theorem forced (m k : Nat) (A : Word) (hb : B ≠ []) (hl : ∀ b ∈ B, b < x) :
    cuts m (A ++ [x] ++ B) k =
      ∑ j ∈ Finset.range k, cuts m (A ++ [x]) j * cuts m B (k-1-j) := by
  induction k generalizing A with
  | zero =>
    rw [cuts,blocked m (x:=x) (by simp) hb hl]; simp
  | succ k ih =>
    rw [at_boundary m k hb hl,Finset.sum_range_succ',add_comm (∑ j ∈ Finset.range k, _)]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,show cuts m (A++[x]) 0 = fertility m (A++[x]) by rfl]
    apply congrArg (fun v : ℕ => fertility m (A ++ [x]) * cuts m B k + v)
    calc
      _ = ∑ i ∈ Finset.range A.length, ∑ j ∈ Finset.range k,
          fertility m ((A ++ [x]).take (i+1)) *
          cuts m ((A ++ [x]).drop (i+1)) j * cuts m B (k-1-j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [List.drop_append_of_le_length (Finset.mem_range.mp hi),ih,Finset.mul_sum]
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

theorem order {i j : Nat} (hA : First m (A ++ [x]) i) (hB : First m B j)
    (hb : B ≠ []) (hl : ∀ b ∈ B, b < x) :
    First m (A ++ [x] ++ B) (i+j+1) ∧
    cuts m (A ++ [x] ++ B) (i+j+1) = cuts m (A ++ [x]) i * cuts m B j := by
  have e : cuts m (A ++ [x] ++ B) (i+j+1) = cuts m (A ++ [x]) i * cuts m B j := by
    rw [forced m _ A hb hl,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · rw [show i+j+1-1-i = j by omega]
    · intro r hr hne
      by_cases h : r < i
      · rw [hA.2 r h,zero_mul]
      · have := Finset.mem_range.mp hr
        rw [hB.2 _ (by omega),mul_zero]
  refine ⟨⟨by rw [e]; exact Nat.mul_pos hA.1 hB.1,?_⟩,e⟩
  intro d hd
  rw [forced m _ A hb hl]
  apply Finset.sum_eq_zero
  intro r hr
  have := Finset.mem_range.mp hr
  by_cases h : r < i
  · rw [hA.2 r h,zero_mul]
  · rw [hB.2 _ (by omega),mul_zero]

end WordForced
#print axioms WordForced.blocked
#print axioms WordForced.forced
#print axioms WordForced.order
