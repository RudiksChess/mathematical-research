import WordEvalBounds
import WordMass
import WordShort

/-! Uniform bounds on the middle record across fresh terminal lifts and
constant words. At capacity two the third copy only multiplies by 1+X. -/
namespace WordEval
open GapSearch WordUpper WordLower WordTortoise

variable {n x a : ℕ} {U : Word}

theorem middle_third (hu : Below x U) :
    cuts 2 (U ++ [x,x] ++ [x]) = boost (cuts 2 (U ++ [x,x])) := by
  funext k
  apply repeat_rule (by simp)
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i ≤ U.length
  · rw [List.drop_append_of_le_length h,List.append_assoc]
    have hl : Below x (U.drop i) := fun b hb => hu b (List.mem_of_mem_drop hb)
    exact (middle_fibre hl).trans (WordMiddle.fibre_double hl).symm
  · have he : i = U.length+1 := by simp at hi; omega
    rw [he,List.drop_append,List.drop_eq_nil_of_le (by omega),Nat.add_sub_cancel_left]
    exact (WordShort.constant_two x).1.trans (WordShort.constant_one x).symm

theorem tri_le (f : Seq) (k : ℕ) :
    WordDouble.tri f k ≤ shift (boost (boost f)) k := by
  rw [WordDouble.tri,shift,boost,boost,boost_eq]
  omega

private theorem ev_zero_seq (n k : ℕ) : ev n (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ev,show shift (fun _ => 0) = (fun _ => 0) by rfl,ih]
    simp

private theorem ev_delta_le (n k : ℕ) : ev n delta k ≤ 1 := by
  cases k with
  | zero => exact zero_le_one
  | succ k =>
    rw [ev,show shift delta = (fun _ => 0) by rfl,ev_zero_seq]
    simp [delta]


section

private theorem evaluate_unit (n k d : ℕ) :
    ev n (boost^[d] delta) k ≤ u n ^ d := by
  induction d with
  | zero => rw [pow_zero]; exact ev_delta_le n k
  | succ d ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact (ev_boost _ _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (u_one n)))

theorem flat (_hn : 0<n) (x a : ℕ) (hlo : 1 ≤ a) (hi : a ≤ 3) :
    E n (List.replicate a x) ≤ u n ^ (3*a) := by
  rw [E,WordShort.constant x a hlo hi]
  exact (evaluate_unit _ _ _).trans (pow_le_pow_right₀ (u_one n) (by omega))


private theorem grow {f g : Seq} (hn : 0<n) {b : ℚ}
    (he : ∀ i, g i ≤ shift (boost (boost f)) i) (hb : ∀ k, ev n f k ≤ b) (k : ℕ) :
    ev n g k ≤ (u n^2 * (n:ℚ)) * b := by
  have hu := zero_le_one.trans (u_one n)
  apply (ev_mono n he k).trans
  apply (ev_shift hn _ _).trans
  have h := (ev_boost n f (k+1)).trans (mul_le_mul_of_nonneg_left (hb _) hu)
  have h' := (ev_boost n (boost f) (k+1)).trans (mul_le_mul_of_nonneg_left h hu)
  apply (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg n : (0:ℚ) ≤ n)).trans
  exact le_of_eq (by ring)


theorem fresh (hn : 0<n) {U : Word} {x a : Nat} (hu : Below x U)
    (hne : U ≠ []) (hlo : 1 ≤ a) (hi : a ≤ 3) :
    E n (WordMass.run U x a) ≤ (u n)^(3*a)*(n:ℚ)^a*E n U := by
  let g := u n^2 * (n:ℚ)
  have hu0 := zero_le_one.trans (u_one n)
  have hn1 : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hu1 : u n ≤ g := by
    have h := pow_le_pow_right₀ (u_one n) (by decide : 1 ≤ (2:ℕ))
    rw [pow_one] at h
    exact h.trans (le_mul_of_one_le_right (sq_nonneg _) hn1)
  have h1 : ∀ k, ev n (cuts 2 (U++[x])) k ≤ g * E n U := by
    apply grow hn _ (ev_le n hne)
    intro i
    exact (fresh_exact hu hne (m:=2) (by decide) i).le
  have h2 : ∀ k, ev n (cuts 2 (U++[x,x])) k ≤ g * (g * E n U) := by
    apply grow hn _ h1
    intro i
    have e : cuts 2 (U++[x,x]) = WordDouble.tri (cuts 2 (U++[x])) := by
      simpa only [List.append_assoc,List.singleton_append] using
        WordDouble.pair hu (m:=2) (by decide)
    rw [e]
    exact tri_le _ _
  have h3 : ∀ k, ev n (cuts 2 (U++[x,x,x])) k ≤ g * (g * (g * E n U)) := by
    intro k
    have e : cuts 2 (U++[x,x,x]) = boost (cuts 2 (U++[x,x])) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using middle_third hu
    rw [e]
    exact (ev_boost _ _ _).trans (mul_le_mul hu1 (h2 _) (ev_nn _ _ _) (hu0.trans hu1))
  apply le_trans (b:=g^a * E n U)
  · unfold E WordMass.run
    rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl
    · rw [pow_one]; exact h1 _
    · rw [pow_two,mul_assoc]; exact h2 _
    · rw [pow_succ',pow_two,mul_assoc g (g*g),mul_assoc g g]; exact h3 _
  · unfold g
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (u_one n) (by omega)) (by positivity)) (E_nonneg n U)

end
end WordEval
#print axioms WordEval.fresh
#print axioms WordEval.flat
