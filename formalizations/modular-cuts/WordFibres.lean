import GapSearch
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card

/-!
# Exact fibres of the executable stack map

At each step the emitted prefix and the remaining stack together contain
precisely the incoming letter and the old stack, including multiplicities.
Thus every input producing w is among the permutations tested by fertility.
This argument applies to the executable map at every natural capacity.
-/

namespace WordFibres

open GapSearch

theorem feed_perm (m a : Nat) (s : Word) :
    ((feed m a s).1 ++ (feed m a s).2).Perm (a :: s) := by
  induction s with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    rw [feed]
    split
    · exact (ih.cons b).trans (List.Perm.swap a b bs)
    · exact List.Perm.refl _

theorem drain_perm (m : Nat) (s x : Word) : (drain m s x).Perm (s ++ x) := by
  induction x generalizing s with
  | nil => simp [drain]
  | cons a xs ih =>
    rw [drain]
    apply List.Perm.trans (List.Perm.append_left (feed m a s).1 (ih (feed m a s).2))
    rw [← List.append_assoc]
    exact ((feed_perm m a s).append_right xs).trans List.perm_middle.symm

theorem conserves (m : Nat) (x : Word) : (drain m [] x).Perm x :=
  drain_perm m [] x

def inputs (m : Nat) (w : Word) : List Word :=
  w.permutations'.eraseDups.filter fun x => drain m [] x == w

theorem mem_inputs {m : Nat} {w x : Word} :
    x ∈ inputs m w ↔ drain m [] x = w := by
  rw [inputs, List.mem_filter, List.mem_eraseDups, List.mem_permutations', beq_iff_eq]
  exact ⟨And.right, fun h => ⟨h ▸ (conserves m x).symm,h⟩⟩

private theorem distinct (xs : List Word) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem inputs_nodup (m : Nat) (w : Word) : (inputs m w).Nodup :=
  (distinct _).filter _

theorem inputs_length (m : Nat) (w : Word) : (inputs m w).length = fertility m w := rfl

theorem input_length {m : Nat} {w x : Word} (hx : x ∈ inputs m w) :
    x.length = w.length := by
  rw [← mem_inputs.mp hx]
  exact (conserves m x).length_eq.symm

/-- A finite set containing exactly the inputs that produce w. -/
def fibre (m : Nat) (w : Word) : Finset Word := (inputs m w).toFinset

@[simp] theorem mem_fibre {m : Nat} {w x : Word} :
    x ∈ fibre m w ↔ drain m [] x = w := List.mem_toFinset.trans mem_inputs

theorem card_fibre (m : Nat) (w : Word) : (fibre m w).card = fertility m w :=
  (List.toFinset_card_of_nodup (inputs_nodup m w)).trans (inputs_length m w)

end WordFibres
#print axioms WordFibres.conserves
#print axioms WordFibres.mem_inputs
#print axioms WordFibres.inputs_nodup
#print axioms WordFibres.input_length
#print axioms WordFibres.mem_fibre
#print axioms WordFibres.card_fibre
