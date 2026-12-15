import Quarter.Layout
import Quarter.Guard
import Quarter.Path

/-! Prime localization and the number of lifts for an actual word. -/
namespace Quarter.Upper
open Fertility Joint List Interval Tortoise Real
local notation "H" => score Fertility.Mode.hare

variable {w : Word} {L : List (ℕ×ℕ)}

theorem localize (bd : Bounded 2 w) (ha : Hare w) (hu : Uniform 2 w)
    (hp : (H w).Prime) (tr : Trace w L) :
    ∃ i v, Reads (letters w) i v ∧ i+v.length ≤ w.length ∧
      Protected (letters w) i v ∧ Spare v ∧ H v = H w ∧
      (L.length : ℤ) ≤ bal v ∧ L.length ≤ inside L i (i+v.length-1) := by
  obtain ⟨i,v,rd,hs,pr,sp,eq,path⟩ := prime_path ha hu hp
  refine ⟨i,v,rd,hs,pr,sp,eq,?_⟩
  rcases path with ⟨rfl,rfl⟩|drop
  · simp only [zero_add,tr.balance,inside_root tr ha.ne,le_refl,and_self]
  have near := spare_inside rd pr sp (layout tr bd) rfl rfl rfl
    (L:=L) (r:=w.length-1) (root_node tr ha.ne) (hs.trans (by omega))
  have := tr.balance
  omega

theorem trace_length (ha : Hare w) (tr : Trace w L) :
    (L.length:ℝ) ≤ 2 * log (H w) := by
  have h := ha.balance
  rw [tr.balance,Int.toNat_natCast] at h
  have h' := log_le_log (by positivity : 0 < (2:ℝ)^L.length)
    (show (2:ℝ)^L.length ≤ H w by exact_mod_cast h)
  rw [log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left Tree.halve (Nat.cast_nonneg (α:=ℝ) L.length)]

end Quarter.Upper
