import WordTortoiseCounts
import WordTortoiseOrder

/-!
# Tortoise leading coefficients at fresh and separated runs

A lower bound on the cut count in the predicted degree suffices. For a
fresh run preserve the first k cuts, then absorb the last separator at the
fresh maximum. For a separated run keep the cuts inside the first piece
list, then apply the same bound to the gap. At two zero orders the
repeated-maximum count supplies the product directly.
-/

namespace WordTortoise
open GapSearch WordUpper WordOrders

variable {A B U : Word} {x a b t s r : Nat}

/-- At capacity one any extra terminal copies of the maximum make
no difference to the uncut fertility. -/
theorem terminal_run (ha : ∀ y ∈ A, y ≤ x) (n : ℕ) :
    fertility 1 (A ++ List.replicate (n+1) x) = fertility 1 (A ++ [x]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ y ∈ A ++ List.replicate n x, y ≤ x := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact ha _ h
      · exact (List.mem_replicate.mp h).2.le
    have he := fertility_separated h (B:=[]) (by simp [Below])
    rw [List.append_nil,show fertility 1 [] = 1 by rfl,mul_one] at he
    rw [List.replicate_succ',← List.append_assoc,← ih,
      List.replicate_succ',← List.append_assoc]
    exact he

theorem fresh_formula (hu : Below x U) (hn : U ≠ []) (hlo : 1 ≤ a) :
    fertility 1 (U ++ List.replicate a x) = 2*cuts 1 U 0 + cuts 1 U 1 := by
  cases a with
  | zero => omega
  | succ n =>
    exact (terminal_run (fun y hy => (hu y hy).le) n).trans (fertility_lift hu hn)

theorem fresh_lower (hu : Below x U) (hn : U ≠ []) (hlo : 1 ≤ a) (k : ℕ) :
    cuts 1 U (k+1) ≤ cuts 1 (U ++ List.replicate a x) k := by
  induction k generalizing U with
  | zero =>
    rw [show cuts 1 (U ++ List.replicate a x) 0 = fertility 1 _ by rfl,
      fresh_formula hu hn hlo]
    exact Nat.le_add_left _ _
  | succ k ih =>
    have hr : List.replicate a x ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [List.length_replicate]; omega
    apply Nat.le_trans _ (boundary 1 k hn hr)
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    rw [cuts]
    apply sum_nat
    intro i hi
    have he := List.mem_range.mp hi
    rw [part,List.take_append_of_le_length (by omega : i+1 ≤ U.length),
      List.drop_append_of_le_length (by omega : i+1 ≤ U.length)]
    apply Nat.mul_le_mul_left
    apply ih (fun y hy => hu y (List.mem_of_mem_drop hy))
    apply List.ne_nil_of_length_pos
    rw [List.length_drop]
    omega

private theorem first_min {w : Word} {i j : ℕ} (hc : First 1 w i) (h : 0 < cuts 1 w j) :
    i ≤ j := le_of_not_gt fun e => h.ne' (hc.2 j e)

theorem full_order (hu : Below x U) (hn : U ≠ []) (hlo : 1 ≤ a) (hi : a ≤ 3)
    (hc : First 1 U t) (hp : First 1 (U ++ List.replicate a x) r)
    (hone : cuts 1 (U ++ List.replicate a x) r = 1) : t = r+1 ∧ cuts 1 U t = 1 := by
  have he := fresh hu hn hlo hi hc hp
  have ht := hc.1
  cases t with
  | zero =>
    have h0 : cuts 1 (U ++ List.replicate a x) 0 = 2*cuts 1 U 0 + cuts 1 U 1 :=
      fresh_formula hu hn hlo
    have hr := first_min (j:=0) hp (by omega)
    rw [show r = 0 by omega] at hone
    omega
  | succ t =>
    have h := fresh_lower hu hn hlo t
    have hr := first_min hp (ht.trans_le h)
    rw [show r = t by omega] at hone
    omega

theorem full_lift (hu : Below x U) (hn : U ≠ []) (hlo : 1 ≤ a) (hi : a ≤ 3)
    (hc : First 1 U t) (hp : First 1 (U ++ List.replicate a x) r)
    (hone : cuts 1 (U ++ List.replicate a x) r = 1) : cuts 1 U t = 1 :=
  (full_order hu hn hlo hi hc hp hone).2

theorem separated_lower (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hlo : 1 ≤ b) (t s : ℕ) :
    cuts 1 (A++[x]) t * cuts 1 B s ≤ cuts 1 (A++[x]++(B++List.replicate b x)) (t+s) := by
  have hn : A++[x] ≠ [] := by simp
  have hr : B++List.replicate b x ≠ [] := by simp [hb]
  induction t generalizing A with
  | zero =>
    rw [zero_add]
    cases s with
    | zero =>
      have hm : ∀ y ∈ A++[x]++B, y ≤ x := by
        intro y hy
        simp only [List.mem_append,List.mem_singleton] at hy
        rcases hy with (h|rfl)|h
        · exact ha _ h
        · exact le_rfl
        · exact (hl _ h).le
      cases b with
      | zero => omega
      | succ b =>
        rw [← List.append_assoc,cuts,cuts,cuts,terminal_run hm b,fertility_separated ha hl]
    | succ s =>
      exact (Nat.mul_le_mul_left _ (fresh_lower hl hb hlo s)).trans (concatenate 1 s hn hr)
  | succ t ih =>
    rw [show t+1+s = (t+s)+1 by omega]
    apply Nat.le_trans _ (boundary 1 (t+s) hn hr)
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    rw [cuts,← List.sum_map_mul_right]
    apply sum_nat
    intro i hi
    have he : i+1 ≤ A.length := by
      have h := List.mem_range.mp hi
      rw [List.length_append,List.length_singleton] at h
      omega
    rw [part,List.take_append_of_le_length (by simp; omega : i+1 ≤ (A++[x]).length),
      List.drop_append_of_le_length (by simp; omega : i+1 ≤ (A++[x]).length),
      List.drop_append_of_le_length he,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact ih (fun y hy => ha y (List.mem_of_mem_drop hy)) (by simp)

theorem gap_order (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hcnt : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (hy : First 1 (A++[x]) t) (hg : First 1 B s)
    (hp : First 1 (A++[x]++(B++List.replicate b x)) r) : t+s = r := by
  exact le_antisymm (separated ha hb hl hlo hi hcnt hy hg hp)
    (first_min hp ((Nat.mul_pos hy.1 hg.1).trans_le (separated_lower ha hb hl hlo t s)))

theorem gap_lead (ha : ∀ a ∈ A, a ≤ x) (hb : B ≠ []) (hl : Below x B)
    (hlo : 1 ≤ b) (hi : b ≤ 2) (hcnt : (A++[x]++(B++List.replicate b x)).count x ≤ 3)
    (hy : First 1 (A++[x]) t) (hg : First 1 B s)
    (hp : First 1 (A++[x]++(B++List.replicate b x)) r)
    (hone : cuts 1 (A++[x]++(B++List.replicate b x)) r = 1) :
    cuts 1 (A++[x]) t = 1 ∧ cuts 1 B s = 1 := by
  have he := separated_lower ha hb hl hlo t s
  rw [gap_order ha hb hl hlo hi hcnt hy hg hp,hone] at he
  exact ⟨le_antisymm ((Nat.le_mul_of_pos_right _ hg.1).trans he) hy.1,
    le_antisymm ((Nat.le_mul_of_pos_left _ hy.1).trans he) hg.1⟩

end WordTortoise
#print axioms WordTortoise.full_order
#print axioms WordTortoise.full_lift
#print axioms WordTortoise.gap_order
#print axioms WordTortoise.gap_lead
