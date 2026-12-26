import WordPositive
import WordOrders

/-! Refining a positive split of an actual word. Using a first boundary A | B,
we count cuts strictly before it and at it separately. The two terms never overlap. -/

namespace WordUpper
open GapSearch WordOrders WordPositive

variable {A B w : Word} {m j : Nat}

def part (m j : Nat) (w : Word) (i : Nat) :=
  fertility m (w.take (i+1)) * cuts m (w.drop (i+1)) j

theorem sum_nat {f g : Nat → Nat} {l : List Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem initial (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [List.range_add,List.map_append,List.sum_append]
  omega

theorem boundary (m j : Nat) (ha : A ≠ []) (hb : B ≠ []) :
    ((List.range (A.length-1)).map (part m j (A++B))).sum + fertility m A * cuts m B j ≤
      cuts m (A++B) (j+1) := by
  have ha' := List.length_pos_iff.mpr ha
  have hb' := List.length_pos_iff.mpr hb
  have h := initial (part m j (A++B)) (a:=A.length-1+1) (b:=(A++B).length-1)
    (by rw [List.length_append]; omega)
  rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at h
  have e : part m j (A++B) (A.length-1) = fertility m A * cuts m B j := by
    rw [part,Nat.sub_add_cancel ha',List.take_left,List.drop_left]
  rw [e] at h
  exact h

theorem concatenate (m j : Nat) (ha : A ≠ []) (hb : B ≠ []) :
    fertility m A * cuts m B j ≤ cuts m (A++B) (j+1) :=
  (Nat.le_add_left _ _).trans (boundary m j ha hb)

theorem refine_boundary (m j : Nat) (ha : A ≠ []) (hb : B ≠ []) :
    cuts m A 1 * cuts m B j + fertility m A * cuts m B (j+1) ≤
      cuts m (A++B) (j+2) := by
  apply Nat.le_trans _ (boundary m (j+1) ha hb)
  apply Nat.add_le_add_right
  change ((List.range (A.length-1)).map (part m 0 A)).sum * cuts m B j ≤ _
  rw [← List.sum_map_mul_right]
  apply sum_nat
  intro i hi
  have hi' := List.mem_range.mp hi
  have hd : A.drop (i+1) ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_drop]
    omega
  dsimp only [part]
  rw [List.take_append_of_le_length (by omega : i+1 ≤ A.length),
    List.drop_append_of_le_length (by omega : i+1 ≤ A.length),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (concatenate m j hd hb)

/-- An estimate on single positive pieces yields the same linear estimate
on every positive coefficient, with a loss of two per piece after scaling. -/
def Bounded (w : Word) := ∀ a, w.count a ≤ 3

theorem Bounded.append : Bounded (A++B) → Bounded A ∧ Bounded B := by
  intro h
  constructor <;> intro a <;> specialize h a <;> rw [List.count_append] at h <;> omega

theorem refine_positive (m n : Nat)
    (base : ∀ A : Word, A ≠ [] → A.length ≤ n → Bounded A → 0 < fertility m A →
      2*A.length ≤ 3*cuts m A 1 + 2)
    (j : Nat) (w : Word) (hw : w ≠ []) (hn : w.length ≤ n) (hbnd : Bounded w) (hp : 0 < cuts m w j) :
    2*w.length ≤ 3*cuts m w (j+1) + 2*(j+1) := by
  induction j generalizing w with
  | zero => exact base w hw hn hbnd hp
  | succ j ih =>
    obtain ⟨ps,rfl,hl,ht⟩ := (positive_cuts m (j+1) w hw).mp hp
    cases ps with
    | nil => simp at hl
    | cons a ps =>
      have ha := ht a (by simp)
      have hfa := (positive_fertility m a).mpr ha.2
      have hpl : ps.length = j+1 := by simp at hl; omega
      have hb : ps.flatten ≠ [] := by
        obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil ps (by intro h; simp [h] at hpl)
        intro he
        exact (ht b (List.mem_cons_of_mem _ hb)).1 ((List.flatten_eq_nil_iff.mp he) b hb)
      have hfb := (positive_cuts m j ps.flatten hb).mpr
        ⟨ps,rfl,hpl,fun b h => ht b (List.mem_cons_of_mem _ h)⟩
      rw [List.flatten_cons,List.length_append] at hn
      rw [List.flatten_cons,List.length_append]
      rw [List.flatten_cons] at hbnd
      obtain ⟨ha0,hb0⟩ := Bounded.append hbnd
      have e1 := base a ha.1 (by omega) ha0 hfa
      have e2 := ih ps.flatten hb (by omega) hb0 hfb
      have e3 := refine_boundary m j ha.1 hb
      have e4 := Nat.le_mul_of_pos_right (cuts m a 1) hfb
      have e5 := Nat.le_mul_of_pos_left (cuts m ps.flatten (j+1)) hfa
      change 2*(a.length + ps.flatten.length) ≤ 3*cuts m (a ++ ps.flatten) (j+2) + 2*(j+2)
      omega

end WordUpper
#print axioms WordUpper.refine_boundary
#print axioms WordUpper.refine_positive
