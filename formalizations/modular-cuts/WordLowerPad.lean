import WordLowerFinish

/-! Padding consumes exactly the unused labels before the final two wraps
and the last triple. The additional two-label join corrects double parity
at no change in alphabet size. -/
namespace WordLower
open GapSearch

def addLeaf (a : Packed) (d : Bool) := join a (leaf d) 1 one

theorem leaf_doubles (a : Packed) (d : Bool) :
    (labels (addLeaf a d) 2).length = (labels a 2).length + if d then 1 else 0 := by
  let b := addLeaf a d
  have count (x : ℕ) : b.w.count x =
      (if x < 1 then 0 else a.w.count (x-1)) +
        (leaf d).w.count x + (if a.n+1 = x then 1 else 0) := by
    change (a.w.map (· + 1) ++ (leaf d).w ++ [a.n+1]).count x = _
    simp only [List.count_append,shift_count,List.count_cons,List.count_nil,zero_add,beq_iff_eq]
  have mid : ((List.range a.n).filter ((fun x => b.w.count x == 2) ∘ Nat.succ)) =
      labels a 2 := by
    apply List.filter_congr
    intro x hx
    have h := List.mem_range.mp hx
    have e := (leaf d).count.out (x:=x+1) (by change 1 ≤ _; omega)
    rw [Function.comp_apply,count,e]
    simp [Nat.ne_of_gt h]
  have last : b.w.count (a.n+1) = 1 := by
    have e := (leaf d).count.out (x:=a.n+1) (by change 1 ≤ _; omega)
    rw [count,e]
    simp [a.count.out le_rfl]
  have first : b.w.count 0 = if d then 2 else 1 := by rw [count]; cases d <;> simp [leaf]
  change ((List.range (a.n+1+1)).filter (fun x => b.w.count x == 2)).length = _
  rw [List.range_succ,List.range_succ_eq_map,List.filter_append,List.filter_cons,
    List.filter_map,mid]
  cases d <;> simp [last,first]

def correct (a : Packed) : Packed := addLeaf a ((labels a 2).length % 2 == 0)

theorem odd_correct (a : Packed) : (labels (correct a) 2).length % 2 = 1 := by
  rw [correct,leaf_doubles]
  simp only [beq_iff_eq]
  split <;> omega

def pairs (a : Packed) : ℕ → Packed
  | 0 => a
  | j+1 => addLeaf (pairs a j) false

theorem pairs_size (a : Packed) (j : ℕ) : (pairs a j).n = a.n + 2*j := by
  induction j with
  | zero => simp [pairs]
  | succ j ih =>
    change (pairs a j).n + 1 + 1 = _
    omega

def pad (K : ℕ) (a : Packed) : Packed :=
  let extra := K-(a.n+5)
  let b := if extra%2 = 0 then a else wrap a
  correct (pairs b (extra/2))

theorem pad_size (K : ℕ) (a : Packed) (h : a.n+5 ≤ K) : (pad K a).n+3 = K := by
  let extra := K-(a.n+5)
  change (pairs (if extra%2 = 0 then a else wrap a) (extra/2)).n+1+1+3 = K
  rw [pairs_size]
  unfold extra
  split
  · omega
  · simp only [wrap]
    omega

theorem pad_parity (K : ℕ) (a : Packed) :
    (leftLabels (pad K a)).length % 2 = 1 ∧ (rightLabels (pad K a)).length % 2 = 1 :=
  parity _ (odd_correct _)

def finish (K : ℕ) (a : Packed) : Word := completion (pad K a)

theorem finish_uniform (K : ℕ) (a : Packed) (h : a.n+5 ≤ K) :
    Uniform K (finish K a) := by
  have he := completion_uniform (pad K a)
  rwa [pad_size K a h] at he

end WordLower
#print axioms WordLower.finish_uniform
