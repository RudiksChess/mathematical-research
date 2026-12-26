import WordFibres
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Exact weak slot counts using actual input tuples. Splitting after the
first output is disjoint since its length determines the boundary. -/
namespace WordSlots
open GapSearch WordFibres

variable {α : Type} [DecidableEq α]

def step (m : Nat) (S : Word → Finset α) (w : Word) : Finset (Word × α) :=
  (Finset.range (w.length+1)).biUnion fun i => fibre m (w.take i) ×ˢ S (w.drop i)

theorem mem_step {m : Nat} {S : Word → Finset α} {f : α → Word}
    (hs : ∀ b u, b ∈ S u ↔ f b = u) {a : Word} {b : α} {w : Word} :
    (a,b) ∈ step m S w ↔ drain m [] a ++ f b = w := by
  simp only [step, Finset.mem_biUnion,Finset.mem_range,Finset.mem_product,mem_fibre,hs]
  constructor
  · rintro ⟨i,_,ha,hb⟩
    rw [ha,hb,List.take_append_drop]
  · intro e
    subst w
    exact ⟨(drain m [] a).length,by rw [List.length_append]; omega,
      List.take_left.symm,List.drop_left.symm⟩

def slots2 (m : Nat) := step m (fibre m)
def slots3 (m : Nat) := step m (slots2 m)
def slots4 (m : Nat) := step m (slots3 m)

theorem mem_slots2 {m : Nat} {w a b : Word} :
    (a,b) ∈ slots2 m w ↔ drain m [] a ++ drain m [] b = w :=
  mem_step (f:=drain m []) (fun _ _ => mem_fibre)

theorem mem_slots3 {m : Nat} {w a b c : Word} :
    (a,b,c) ∈ slots3 m w ↔ drain m [] a ++ drain m [] b ++ drain m [] c = w := by
  rw [slots3,mem_step (f:=fun p : Word × Word => drain m [] p.1 ++ drain m [] p.2)
    (fun _ _ => mem_slots2),List.append_assoc]

theorem mem_slots4 {m : Nat} {w a b c d : Word} :
    (a,b,c,d) ∈ slots4 m w ↔ drain m [] a ++ drain m [] b ++ drain m [] c ++ drain m [] d = w := by
  rw [slots4,mem_step (f:=fun p : Word × Word × Word =>
    drain m [] p.1 ++ drain m [] p.2.1 ++ drain m [] p.2.2) (fun _ _ => mem_slots3)]
  simp [List.append_assoc]

theorem card_step (m : Nat) (S : Word → Finset α) (w : Word) :
    (step m S w).card = ∑ i ∈ Finset.range (w.length+1),
      fertility m (w.take i) * (S (w.drop i)).card := by
  unfold step
  rw [Finset.card_biUnion]
  · simp only [Finset.card_product,card_fibre]
  · intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    have he := (mem_fibre.mp (Finset.mem_product.mp ha).1).symm.trans
      (mem_fibre.mp (Finset.mem_product.mp hb).1)
    have h := congrArg List.length he
    rw [List.length_take,List.length_take] at h
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    omega

theorem empty_step (m : Nat) (S : Word → Finset α) :
    (step m S []).card = (S []).card := by
  rw [card_step]
  simp [show fertility m [] = 1 by rfl]

def inner (m : Nat) (w : Word) (f : Word → Nat) :=
  ((List.range (w.length-1)).map fun i => fertility m (w.take (i+1))*f (w.drop (i+1))).sum

theorem split_step (m : Nat) (S : Word → Finset α) (w : Word) (hw : w ≠ [])
    (hs : (S []).card = 1) :
    (step m S w).card = (S w).card + fertility m w + inner m w (fun u => (S u).card) := by
  rw [card_step,Finset.sum_range_succ]
  have hl := List.length_pos_iff.mpr hw
  have hlast : w.take w.length = w := by simp
  rw [hlast,List.drop_length,hs,mul_one]
  conv_lhs => lhs; arg 1; rw [show w.length = w.length-1+1 by omega]
  rw [Finset.sum_range_succ',List.take_zero,List.drop_zero,show fertility m [] = 1 by rfl,one_mul]
  rw [show Finset.range (w.length-1) = (List.range (w.length-1)).toFinset by ext i; simp,
    List.sum_toFinset _ List.nodup_range]
  unfold inner
  exact (Nat.add_assoc _ _ _).trans (Nat.add_comm _ _)

omit [DecidableEq α] in
theorem inner_linear (m : Nat) (w : Word) (S : Word → Finset α) (a b c : Nat)
    (h : ∀ u : Word, u ≠ [] → (S u).card = a*cuts m u 0 + b*cuts m u 1 + c*cuts m u 2) :
    inner m w (fun u => (S u).card) = a*cuts m w 1 + b*cuts m w 2 + c*cuts m w 3 := by
  change _ = a*cuts m w (0+1) + b*cuts m w (1+1) + c*cuts m w (2+1)
  rw [inner,cuts,cuts,cuts]
  rw [← List.sum_map_mul_left,← List.sum_map_mul_left,← List.sum_map_mul_left,
    ← List.sum_map_add,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have he : w.drop (i+1) ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_drop]
    have := List.mem_range.mp hi
    omega
  rw [h _ he]
  ring

theorem card_slots2 (m : Nat) (w : Word) (hw : w ≠ []) :
    (slots2 m w).card = 2*cuts m w 0 + cuts m w 1 := by
  have h : (fibre m []).card = 1 := by rw [card_fibre]; rfl
  rw [slots2,split_step m _ w hw h,card_fibre,inner_linear m w _ 1 0 0
    (fun u _ => by simp [card_fibre,cuts]),show cuts m w 0 = fertility m w by rfl]
  ring

theorem card_slots3 (m : Nat) (w : Word) (hw : w ≠ []) :
    (slots3 m w).card = 3*cuts m w 0 + 3*cuts m w 1 + cuts m w 2 := by
  have h : (slots2 m []).card = 1 := by rw [slots2,empty_step,card_fibre]; rfl
  rw [slots3,split_step m _ w hw h,card_slots2 _ _ hw,inner_linear m w _ 2 1 0
    (fun u hu => by simp [card_slots2 m u hu]),show cuts m w 0 = fertility m w by rfl]
  ring

theorem card_slots4 (m : Nat) (w : Word) (hw : w ≠ []) :
    (slots4 m w).card = 4*cuts m w 0 + 6*cuts m w 1 + 4*cuts m w 2 + cuts m w 3 := by
  have h : (slots3 m []).card = 1 := by
    rw [slots3,empty_step,slots2,empty_step,card_fibre]; rfl
  rw [slots4,split_step m _ w hw h,card_slots3 _ _ hw,inner_linear m w _ 3 3 1
    (fun u hu => by simp [card_slots3 m u hu]),show cuts m w 0 = fertility m w by rfl]
  ring
end WordSlots
#print axioms WordSlots.mem_slots4
#print axioms WordSlots.card_slots2
#print axioms WordSlots.card_slots3
#print axioms WordSlots.card_slots4
