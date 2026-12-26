import WordLowerBlocks

/-! Completion by two tight permutations. We reserve the two newest
double letters for the first permutation and for the joining root. -/
namespace WordLower
open GapSearch

def labels (a : Packed) (d : ℕ) : Word :=
  (List.range a.n).filter (fun x => a.w.count x == d)

theorem count_labels (a : Packed) (d x : ℕ) :
    (labels a d).count x = if x < a.n ∧ a.w.count x = d then 1 else 0 := by
  unfold labels
  rw [List.Nodup.count (List.nodup_range.filter _)]
  simp only [List.mem_filter,List.mem_range,beq_iff_eq]

/-- Peel the two extremes of the sorted list and use the largest as root. -/
def weave : Word → Word
  | [] => []
  | [x] => [x]
  | x::y::xs => weave (y::xs).dropLast ++ [x,(y::xs).getLast (by simp)]
termination_by l => l.length
decreasing_by simp

theorem count_weave (l : Word) (v : ℕ) : (weave l).count v = l.count v := by
  match l with
  | [] | [_] => rw [weave]
  | x::y::xs =>
    have h := congrArg (List.count v) (List.dropLast_append_getLast (l:=y::xs) (by simp))
    rw [weave,List.count_append,count_weave]
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
termination_by l.length
decreasing_by simp

def tight (l : Word) := weave (l.mergeSort (· ≤ ·))

theorem count_tight (l : Word) (v : ℕ) : (tight l).count v = l.count v :=
  (count_weave _ _).trans ((List.mergeSort_perm _ _).count_eq _)

def splitAt (a : Packed) := if (labels a 1).length % 2 = 0 then 1 else 0
def leftLabels (a : Packed) := labels a 1 ++ (labels a 2).drop (splitAt a) ++ [a.n]
def rightLabels (a : Packed) := labels a 1 ++ (labels a 2).take (splitAt a)

/-- Both lists have odd positive length. -/
theorem parity (a : Packed) (h : (labels a 2).length % 2 = 1) :
    (leftLabels a).length % 2 = 1 ∧ (rightLabels a).length % 2 = 1 := by
  simp only [leftLabels,rightLabels,List.length_append,List.length_drop,List.length_take,
    List.length_singleton,splitAt]
  split <;> omega

def completion (a : Packed) : Word :=
  (wrap (wrap a)).w ++ tight (leftLabels a) ++ tight (rightLabels a) ++
    [a.n+1] ++ List.replicate 3 (a.n+2)

private theorem old_count (a : Packed) (x : ℕ) :
    a.w.count x + 2*(labels a 1).count x + (labels a 2).count x =
      if x < a.n then 3 else 0 := by
  rw [count_labels,count_labels]
  have h := a.count x
  split_ifs at * <;> omega

theorem completion_count (a : Packed) (x : ℕ) :
    (completion a).count x = if x < a.n+3 then 3 else 0 := by
  have h := old_count a x
  have e := congrArg (List.count x) (List.take_append_drop (splitAt a) (labels a 2))
  rw [List.count_append] at e
  simp only [completion,wrap,leftLabels,rightLabels,List.count_append,count_tight,
    List.count_replicate,List.count_cons,List.count_nil,beq_iff_eq]
  split_ifs at * <;> omega

def Uniform (K : ℕ) (w : Word) : Prop :=
  (w.length = 3*K ∧ ∀ x ∈ w, x < K) ∧ ∀ x < K, w.count x = 3

theorem completion_uniform (a : Packed) : Uniform (a.n+3) (completion a) := by
  let r := List.range (a.n+3)
  have hp : (completion a).Perm (r ++ r ++ r) := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [completion_count,r,List.count_append,List.count_range]
    split <;> decide
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hp.length_eq]
    simp only [r,List.length_append,List.length_range]
    omega
  · intro x hx
    rw [← List.count_pos_iff,completion_count] at hx
    split at hx <;> omega
  · intro x hx
    rw [completion_count,if_pos hx]

end WordLower
#print axioms WordLower.completion_uniform
