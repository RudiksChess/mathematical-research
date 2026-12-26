import WordLowerWitness
import WordLowerUnit

/-! An alphabet-independent uniform bound for all short words.
The finite maximum covers every sparse spelling because increasing
relabelings preserve each cut coefficient. -/
namespace WordShort
open GapSearch WordLower WordOrders

/-- Computable, deliberately inefficient. The innermost range is empty
for length zero, and only nonempty words are covered by bounded. -/
def bound (D : Nat) :=
  1 + (Finset.range (D+1)).sup (fun n =>
    (lists (List.range D) n).toFinset.sup (fun w =>
      (Finset.range n).sup (fun i => cuts 2 w i)))

theorem bounded (D : Nat) (w : Word) (hn : w ≠ []) (hd : w.length ≤ D)
    (hc : ∀ a, w.count a ≤ 3) (i : Nat) : cuts 2 w i ≤ bound D := by
  by_cases hi : w.length ≤ i
  · rw [vanishes 2 i w hn hi]
    exact Nat.zero_le _
  have hb : ∀ a ∈ w, a < w.max hn + 1 := fun _ h => Nat.lt_succ_of_le (List.le_max_of_mem h)
  obtain ⟨B,f,hf,he,_,hB⟩ := compressBelow w _ hn hb (fun a _ => hc a)
  have hl : B.w.length = w.length := by simpa using congrArg List.length he
  have hs : B.w ∈ (lists (List.range D) w.length).toFinset := by
    refine List.mem_toFinset.mpr ((lists_spec _ _ _).mpr ⟨hl,?_⟩)
    intro a ha
    apply List.mem_range.mpr
    by_contra! hh
    exact List.count_eq_zero.mp (B.count.out (by omega : B.n ≤ a)) ha
  have h0 : cuts 2 w i = cuts 2 B.w i := by rw [← cuts_map hf 2 B.w i,he]
  rw [bound,h0]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply Nat.le_trans _ (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))
  apply Nat.le_trans _ (Finset.le_sup hs)
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_ge hi))

theorem finite (D : Nat) : ∃ L : Nat, 0 < L ∧ ∀ w : Word, w ≠ [] → w.length ≤ D →
    (∀ a, w.count a ≤ 3) → ∀ i, cuts 2 w i ≤ L :=
  ⟨bound D,by unfold bound; omega,bounded D⟩

private theorem zero_constant (a : Nat) (hlo : 1 ≤ a) (hi : a ≤ 3) :
    cuts 2 (List.replicate a 0) = boost^[a-1] delta := by
  funext i
  by_cases h : 3 ≤ i
  · rw [vanishes 2 _ _ (by simp; omega) (by simp; omega)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 3 k]
    rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl <;> rfl
  rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl <;>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem constant (x a : Nat) (hlo : 1 ≤ a) (hi : a ≤ 3) :
    cuts 2 (List.replicate a x) = boost^[a-1] delta := by
  funext i
  have hf : StrictMono (fun n : Nat => n+x) := fun _ _ h => Nat.add_lt_add_right h x
  have he := cuts_map hf 2 (List.replicate a 0) i
  rw [List.map_replicate,Nat.zero_add,zero_constant a hlo hi] at he
  exact he

theorem constant_one (x : Nat) : cuts 2 [x] 0 = 1 := WordOrders.singleton _ _

theorem constant_two (x : Nat) : cuts 2 [x,x] 0 = 1 ∧ cuts 2 [x,x] 1 = 1 := by
  change cuts 2 (List.replicate 2 x) 0 = 1 ∧ cuts 2 (List.replicate 2 x) 1 = 1
  rw [constant _ _ (by decide) (by decide)]
  decide

theorem constant_three (x : Nat) :
    cuts 2 [x,x,x] 0 = 1 ∧ cuts 2 [x,x,x] 1 = 2 ∧ cuts 2 [x,x,x] 2 = 1 := by
  change cuts 2 (List.replicate 3 x) 0 = 1 ∧ cuts 2 (List.replicate 3 x) 1 = 2 ∧
    cuts 2 (List.replicate 3 x) 2 = 1
  rw [constant _ _ (by decide) (by decide)]
  decide

end WordShort
#print axioms WordShort.finite
#print axioms WordShort.constant
#print axioms WordShort.constant_three
