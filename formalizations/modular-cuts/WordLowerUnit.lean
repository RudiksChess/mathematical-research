import WordLowerDerived
import WordMiddleCross
import WordUpperSeparated

/-! The unit words and the double-maximum wrapper used in the
lower realization, including all cut coefficients. -/
namespace WordLower
open GapSearch WordOrders WordTortoise WordUpper

def delta : ℕ → ℕ
  | 0 => 1
  | _+1 => 0

theorem conv_delta (f : ℕ → ℕ) : convolution f delta = f := by
  funext k
  rw [convolution,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp [delta]
  · intro j hj hne
    have h := Finset.mem_range.mp hj
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k-j ≠ 0 by omega)
    rw [hi,delta,mul_zero]

variable {m : ℕ}

theorem leaf_record (hm : m=1 ∨ m=2 ∨ m=3) (d : Bool) :
    cuts m (leaf d).w = boost^[if d then 1 else 0] delta := by
  funext k
  cases d with
  | false =>
    change cuts m [0] k = delta k
    cases k with
    | zero => exact WordOrders.singleton m 0
    | succ k => exact vanishes _ _ _ (by simp) (by simp)
  | true =>
    change cuts m [0,0] k = boost delta k
    match k with
    | 0 => rcases hm with rfl|rfl|rfl <;> decide +kernel
    | 1 => exact monic _ _ _ rfl
    | k+2 => exact vanishes _ _ _ (by simp) (by simp)

theorem join_unit {a b : Packed} {n : ℕ} (hm : m=1 ∨ m=2 ∨ m=3)
    (hb : cuts m b.w = boost^[n] delta) :
    cuts m (join a b 1 one).w = boost^[n+2] (cuts m a.w) := by
  have he := boost_convolution (cuts m a.w) delta 0 n
  rw [zero_add,conv_delta,Function.iterate_zero_apply] at he
  rw [join_record a b hm,hb,← he,← Function.iterate_add_apply,Nat.add_comm]

theorem unit_record (hm : m=1 ∨ m=2 ∨ m=3) (n : ℕ) (hn : 0<n) :
    (unit n).w.length = n ∧ cuts m (unit n).w = boost^[n-1] delta := by
  match n with
  | 0 => omega
  | 1 => exact ⟨rfl,leaf_record hm false⟩
  | 2 => exact ⟨rfl,leaf_record hm true⟩
  | i+3 =>
    obtain ⟨hl,hr⟩ := unit_record hm (i+1) (by omega)
    rw [unit,join_len,hl,join_unit hm (leaf_record hm false),hr,← Function.iterate_add_apply]
    exact ⟨rfl,by rw [show (if false = true then 1 else 0) + 2 + (i + 1 - 1) = i+3-1 by
      simp; omega]⟩

theorem wrap_tail (a : Packed) (hm : m=1 ∨ m=2 ∨ m=3) (k : ℕ) :
    cuts m (wrap a).w (k+1) = boost^[2] (cuts m a.w) (k+1) := by
  let x := a.n
  change cuts m ([x]++a.w++[x]) (k+1) = _
  rw [WordForced.cut_sum,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (by simp))]
  · change fertility m [x] * cuts m (a.w++[x]) k = _
    rw [WordOrders.singleton,one_mul]
    exact fresh_exact a.lt a.ne hm k
  · intro i hi hne
    have hl := Finset.mem_range.mp hi
    simp only [List.length_append,List.length_singleton] at hl
    rw [List.take_append_of_le_length (by simp; omega : i+1 ≤ ([x]++a.w).length),
      List.take_append,List.take_of_length_le (by simp),List.length_singleton,Nat.add_sub_cancel]
    have hz := WordForced.blocked m (x:=x) (A:=[x]) (B:=a.w.take i)
      (by simp) (by apply List.ne_nil_of_length_pos; rw [List.length_take]; omega)
      (fun y h => a.lt y (List.mem_of_mem_take h))
    rw [hz,zero_mul]

theorem wrap_zero (a : Packed) (hm : m=2 ∨ m=3) : cuts m (wrap a).w 0 = 0 := by
  let x := a.n
  have hc : ([]++[x]++(a.w++[x])).count x ≤ 3 := by
    simp [List.count_append,List.count_eq_zero.mpr a.lt.no,x]
  change fertility m ([x]++a.w++[x]) = 0
  rw [List.append_assoc]
  rcases hm with rfl|rfl
  · by_contra! h
    obtain ⟨i,hi,_⟩ := first_exists 2 ([]++[x]) (by simp)
    have := WordMiddle.crossing (b:=1) (by simp) a.ne a.lt (by decide) (by decide)
      hc hi (Nat.pos_of_ne_zero h)
    omega
  · apply separated_zero (x:=x) (by simp) (by simp) _ hc
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ a.ne
    refine ⟨?_,y,List.mem_append_left _ hy,a.lt y hy⟩
    intro z hz
    rcases List.mem_append.mp hz with e|e
    · exact (a.lt z e).le
    · simp at e; exact e.le

theorem wrap_record (a : Packed) (hm : m=1 ∨ m=2 ∨ m=3)
    (hz : m=1 ∨ cuts m a.w 0 = 0) :
    cuts m (wrap a).w = boost^[2] (cuts m a.w) := by
  funext k
  cases k with
  | succ k => exact wrap_tail a hm k
  | zero =>
    rcases hm with rfl|hm
    · have h := fertility_separated (P:=[]) (by simp) a.lt
      rw [List.nil_append,WordOrders.singleton,one_mul] at h
      exact h
    · rw [wrap_zero _ hm]
      exact (hz.resolve_left (by omega)).symm

end WordLower
#print axioms WordLower.unit_record
#print axioms WordLower.wrap_record
