import WordEvalBounds
import WordMiddleExact
import WordMass

/-! Truncating a product of nonnegative series gives an upper bound
by the product of truncations. We apply it to the actual cut recurrence. -/
namespace WordEval
open WordUpper GapSearch WordOrders WordTortoise

theorem ev_mul (n a : Nat) (f : Seq) (k : Nat) :
    ev n (fun i => a * f i) k = (a:ℚ)*ev n f k := by
  induction k generalizing f with
  | zero => simp [ev]
  | succ k ih =>
    rw [ev,ev,show shift (fun i => a * f i) = (fun i => a * shift f i) from rfl,ih]
    push_cast
    ring

theorem shift_conv (f g : Seq) : shift (convolution f g) =
    fun i => f 0 * shift g i + convolution (shift f) g i := by
  funext i
  rw [shift,convolution,Finset.sum_range_succ',add_comm]
  simp [shift,convolution]

theorem ev_conv (n : Nat) (f g : Seq) (k : Nat) :
    ev n (convolution f g) k ≤ ev n f k * ev n g k := by
  induction k generalizing f with
  | zero => simp [ev]
  | succ k ih =>
    rw [ev,shift_conv,ev_add n (fun i => f 0 * shift g i),ev_mul,
      show convolution f g 0 = f 0 * g 0 by simp [convolution],Nat.cast_mul]
    have h := (ih (shift f)).trans
      (mul_le_mul_of_nonneg_left (ev_succ n g k) (ev_nn _ _ _))
    apply (add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add le_rfl h) (Nat.cast_nonneg _))).trans
    simp only [ev]
    exact le_of_eq (by ring)

theorem split_bound (n : Nat) {Y B : Word} (hy : Y ≠ []) (hb : B ≠ []) (k : Nat) :
    ev n (prev (convolution (cuts 2 Y) (cuts 2 B))) k ≤ E n Y * E n B / n := by
  apply (ev_prev _ _ _).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (ev_conv _ _ _ _).trans
    (mul_le_mul (ev_le n hy _) (ev_le n hb _) (ev_nn _ _ _) (E_nonneg _ _))

theorem forced (n : Nat) {A B : Word} {x : Nat} (hb : B ≠ []) (hl : Below x B) :
    E n (A++[x]++B) ≤ E n (A++[x]) * E n B / n := by
  unfold E
  rw [forced_series 2 hb hl]
  exact split_bound n (by simp) hb _

theorem fert_le (n : Nat) {w : Word} (hw : w ≠ []) : (fertility 2 w:ℚ) ≤ E n w := by
  apply le_trans _ (ev_le n hw 1)
  simp [ev,cuts]

theorem separated {n : Nat} (hn : 0<n) {A B : Word} {x b : Nat}
    (ha : ∀ a ∈ A, a ≤ x) (hne : B ≠ []) (hb : Below x B) (hlo : 1 ≤ b) (hi : b ≤ 2)
    (hc : (WordMass.gap A B x b).count x ≤ 3) :
    E n (WordMass.gap A B x b) ≤ E n (A++[x])*E n (B++List.replicate b x)/n +
      (if b=2 then (fertility 2 B:ℚ)*(1+n)*E n (A++[x]) else 0) := by
  have he := funext (WordMiddle.separated_exact ha hne hb hlo hi hc)
  unfold WordMass.gap E
  rw [he,ev_add]
  apply add_le_add (split_bound n (by simp) (by simp [hne]) _)
  split
  next h =>
    simp only [h]
    rw [ev_mul,ev_add]
    have hY : A++[x] ≠ [] := by simp
    apply le_trans _ (le_of_eq (show (fertility 2 B:ℚ) *
      (E n (A++[x]) + (n:ℚ)*E n (A++[x])) =
      (fertility 2 B:ℚ)*(1+n)*E n (A++[x]) by ring))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (ev_le n hY _) ((ev_shift hn (cuts 2 (A++[x])) _).trans
      (mul_le_mul_of_nonneg_left (ev_le n hY _) (by positivity)))
  next h =>
    have ez (k : Nat) : ev n (fun _ => 0) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [ev,show shift (fun _ => 0) = (fun _ => 0) from rfl,ih]
        simp
    exact (ez _).le

end WordEval
#print axioms WordEval.forced
#print axioms WordEval.separated
