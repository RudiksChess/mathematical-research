import WordDouble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite evaluation of the middle cut record at 1/n. All intermediate
power series estimates use natural coefficients and rational values. -/
namespace WordEval
open GapSearch WordOrders WordLower WordTortoise
abbrev Seq := ℕ → ℕ
def shift (f : Seq) (i : ℕ) := f (i+1)
def u (n : Nat) : ℚ := 1+1/(n:ℚ)
def ev (n : Nat) (f : Seq) : ℕ → ℚ
  | 0 => 0
  | d+1 => f 0 + ev n (shift f) d / n
def E (n : Nat) (w : Word) : ℚ := ev n (cuts 2 w) w.length

theorem u_one (n : Nat) : 1 ≤ u n := by
  unfold u
  exact le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg _))

theorem ev_nn (n : Nat) (f : Seq) (d : ℕ) : 0 ≤ ev n f d := by
  induction d generalizing f with
  | zero => exact le_rfl
  | succ d ih => rw [ev]; exact add_nonneg (by positivity) (div_nonneg (ih _) (by positivity))

theorem E_nonneg (n : Nat) (w : Word) : 0 ≤ E n w := ev_nn _ _ _

theorem ev_list (n : Nat) (f : Seq) (d : ℕ) :
    EndpointUpper.evaluate n ((List.range d).map f) = ev n f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,EndpointUpper.evaluate,ih,ev]
    rfl

theorem evaluated (n : Nat) (w : Word) (hw : 3 ≤ w.length) :
    EndpointUpper.evaluate n (cuts 2 w 0 :: cuts 2 w 1 :: cuts 2 w 2 ::
      ((List.range (w.length-3)).map fun i => cuts 2 w (i+3))) = E n w := by
  rw [E,show w.length = w.length - 3 + 3 by omega,ev,ev,ev,
    EndpointUpper.evaluate,EndpointUpper.evaluate,EndpointUpper.evaluate,ev_list]
  rfl

end WordEval
#print axioms WordEval.evaluated
