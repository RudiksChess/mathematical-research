import WordEvaluation

/-! Monotonicity, stabilization and shifts for truncated evaluation. -/
namespace WordEval
open GapSearch WordOrders WordLower WordTortoise

theorem ev_mono (n : Nat) {f g : Seq} (h : ∀ i, f i ≤ g i) (k : Nat) :
    ev n f k ≤ ev n g k := by
  induction k generalizing f g with
  | zero => exact le_rfl
  | succ k ih =>
    rw [ev,ev]
    exact add_le_add (by exact_mod_cast h 0)
      (div_le_div_of_nonneg_right (ih (fun i => h (i+1))) (Nat.cast_nonneg _))

theorem ev_succ (n : Nat) (f : Seq) (k : Nat) : ev n f k ≤ ev n f (k+1) := by
  induction k generalizing f with
  | zero => exact ev_nn n f 1
  | succ k ih =>
    simp only [ev]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (ih _) (Nat.cast_nonneg _))

theorem ev_stop (n : Nat) (f : Seq) (k : Nat) (h : f k = 0) :
    ev n f (k+1) = ev n f k := by
  induction k generalizing f with
  | zero => simp [ev,h]
  | succ k ih =>
    rw [ev,ih (shift f) h,ev]

theorem ev_le (n : Nat) {w : Word} (hw : w ≠ []) (k : Nat) :
    ev n (cuts 2 w) k ≤ E n w := by
  unfold E
  rcases le_total k w.length with h|h
  · exact monotone_nat_of_le_succ (ev_succ n (cuts 2 w)) h
  · induction k,h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [ev_stop _ _ _ (vanishes _ _ _ hw hk)]
      exact ih

theorem ev_shift {n : Nat} (hn : 0<n) (f : Seq) (k : Nat) :
    ev n (shift f) k ≤ (n:ℚ) * ev n f (k+1) := by
  rw [ev,mul_add,mul_div_cancel₀ _ (by positivity : (n:ℚ) ≠ 0)]
  exact le_add_of_nonneg_left (by positivity)

theorem ev_add (n : Nat) (f g : Seq) (k : Nat) :
    ev n (fun i => f i + g i) k = ev n f k + ev n g k := by
  induction k generalizing f g with
  | zero => simp [ev]
  | succ k ih =>
    rw [ev,ev,ev,show shift (fun i => f i + g i) = (fun i => shift f i + shift g i) from rfl,ih]
    push_cast
    ring

theorem ev_prev (n : Nat) (f : Seq) (k : Nat) : ev n (prev f) k ≤ ev n f k / n := by
  apply (ev_succ n (prev f) k).trans
  rw [ev,prev,Nat.cast_zero,zero_add]
  exact le_rfl

theorem ev_boost (n : Nat) (f : Seq) (k : Nat) :
    ev n (boost f) k ≤ u n * ev n f k := by
  rw [show boost f = (fun i => f i + prev f i) from funext (boost_eq f),ev_add]
  apply (add_le_add le_rfl (ev_prev n f k)).trans
  unfold u
  exact le_of_eq (by ring)

end WordEval
#print axioms WordEval.ev_le
#print axioms WordEval.ev_boost
