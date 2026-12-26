import WordLowerZero

/-! Two checks on the local identities. Aligned records transport initial
zeros and designated coefficients to the other word. The first tight
permutation ends above every letter of the second one. -/
namespace WordLower
open GapSearch

def Initial (f : ℕ → ℕ) (j b : ℕ) := f j = b ∧ ∀ i < j, f i = 0

theorem boost_initial (f : ℕ → ℕ) (j b : ℕ) :
    Initial (boost f) j b ↔ Initial f j b := by
  have z : (∀ i < j, boost f i = 0) ↔ ∀ i < j, f i = 0 := by
    constructor
    · intro h i hi
      have he := h i hi
      cases i with
      | zero => exact he
      | succ i => rw [boost] at he; omega
    · intro h i hi
      cases i with
      | zero => exact h _ hi
      | succ i => rw [boost,h _ hi,h _ (by omega),add_zero]
  unfold Initial
  rw [z]
  cases j with
  | zero => rfl
  | succ j =>
    rw [boost]
    constructor
    · rintro ⟨h,hz⟩
      rw [hz j (by omega),add_zero] at h
      exact ⟨h,hz⟩
    · rintro ⟨h,hz⟩
      exact ⟨by rw [hz j (by omega),add_zero,h],hz⟩

theorem boosts_initial (f : ℕ → ℕ) (n j b : ℕ) :
    Initial (boost^[n] f) j b ↔ Initial f j b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',boost_initial,ih]

theorem Aligned.starts_iff {w v : Word} (h : Aligned w v) (m j b : ℕ)
    (hm : m = 1 ∨ m = 3) : Starts m w j b ↔ Starts m v j b := by
  change Initial (cuts m w) j b ↔ Initial (cuts m v) j b
  rw [← boosts_initial (cuts m w) v.length,h m hm,boosts_initial]

theorem Stage.other {a b : Packed} {t u δ h m : ℕ} (s : Stage a b t u δ h m) :
    Starts 1 b.w t 1 ∧ Starts 3 b.w (u+δ) h :=
  ⟨(s.agreement.starts_iff _ _ _ (Or.inl rfl)).mp s.tortoise,
   (s.agreement.starts_iff _ _ _ (Or.inr rfl)).mp s.hare⟩

theorem weave_last (l : Word) : (weave l).getLast? = l.getLast? := by
  match l with
  | [] | [_] => rw [weave]
  | x::y::ys =>
    rw [weave,List.getLast?_eq_some_getLast (by simp),List.getLast?_eq_some_getLast (by simp)]
    simp [List.getLast_cons (by simp : y::ys ≠ [])]

theorem label_lt {a : Packed} {x d : ℕ} (h : x ∈ labels a d) : x < a.n :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem left_ends (a : Packed) : (tight (leftLabels a)).getLast? = some a.n := by
  let l := (leftLabels a).mergeSort (· ≤ ·)
  have hp : l.Perm (leftLabels a) := List.mergeSort_perm _ _
  have he : a.n ∈ l := hp.mem_iff.mpr (by simp [leftLabels])
  have ne : l ≠ [] := by intro e; rw [e] at he; contradiction
  have hs : l.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le:=fun x y : ℕ => decide (x ≤ y))
      (by simp; omega) (by simp; omega) (leftLabels a)
    simpa [l] using h
  have hi : a.n ≤ l.getLast ne := hs.rel_getLast he
  have hj : l.getLast ne ≤ a.n := by
    have h := hp.mem_iff.mp (List.getLast_mem ne)
    simp only [leftLabels,List.mem_append,List.mem_singleton] at h
    rcases h with (h|h)|h
    · exact (label_lt h).le
    · exact (label_lt (List.mem_of_mem_drop h)).le
    · exact h.le
  change (weave l).getLast? = _
  rw [weave_last,List.getLast?_eq_some_getLast ne,Nat.le_antisymm hj hi]

theorem right_below (a : Packed) (x : ℕ) (hx : x ∈ tight (rightLabels a)) : x < a.n := by
  rw [← List.count_pos_iff,count_tight,List.count_pos_iff] at hx
  rcases List.mem_append.mp hx with h|h
  · exact label_lt h
  · exact label_lt (List.mem_of_mem_take h)

end WordLower
#print axioms WordLower.Stage.other
#print axioms WordLower.left_ends
#print axioms WordLower.right_below
