import Quarter.Interval
import Joint.Reduction
import Mathlib.NumberTheory.Chebyshev

namespace Quarter.Interval
open Fertility Joint List

def letters (w : Word) (i : ℕ) : ℕ :=
  if h : i < w.length then w[i] else w.sum+i+1

def Reads (W : ℕ → ℕ) (l : ℕ) (u : Word) : Prop :=
  ∀ (i : ℕ) (hi : i < u.length), W (l+i) = u[i]

def levels (W : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => levels W n + Joint.cmp (W n) (W (n+1))

def inside (xs : List (ℕ×ℕ)) (l r : ℕ) :=
  (xs.filter (fun x => decide (l ≤ x.1 ∧ x.1+x.2 ≤ r+1))).length

variable {W : ℕ → ℕ} {l : ℕ} {u v w : Word} {x : ℕ}

theorem reads_letters (w : Word) : Reads (letters w) 0 w := by
  intro i hi
  simp [letters,hi]

theorem Reads.left (h : Reads W l (u ++ v)) : Reads W l u := by
  intro i hi
  rw [h i (by simp;omega),getElem_append_left hi]

theorem Reads.right (h : Reads W l (u ++ v)) : Reads W (l+u.length) v := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simp;omega),getElem_append_right (by omega)]
  simp

theorem Reads.last (h : Reads W l (u ++ [x])) : W (l+u.length) = x := by
  simpa using h.right 0 (by simp)

theorem Reads.head (h : Reads W l (x::u)) : W l = x := by
  have e := h 0 (by simp); rw [Nat.add_zero] at e; exact e

theorem Reads.tail (h : Reads W l (x::u)) : Reads W (l+1) u := by
  exact (Reads.right (u:=[x]) h)

theorem level_diff (h : Reads W l u) (ne : u ≠ []) :
    levels W (l+u.length-1) - levels W l = bal u := by
  induction u generalizing l with
  | nil => contradiction
  | cons x u ih =>
    cases u with
    | nil => simp [bal]
    | cons y ys =>
      have t := ih h.tail (by simp)
      rw [levels, h.head, h.tail.head] at t
      rw [bal]
      simp only [length_cons] at t ⊢
      rw [show l + (ys.length + 1 + 1) - 1 = l+1 + (ys.length + 1) - 1 by omega]
      omega

end Quarter.Interval
