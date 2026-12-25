import Channel

open PowerSeries
namespace ModularCuts
noncomputable section
variable {R : Type*} [CommRing R]

@[simp] lemma shift_zero : shift (0 : R⟦X⟧) = 0 := by
  apply PowerSeries.ext
  intro i
  simp [shift,coeff_mk]

@[simp] lemma shift_one : shift (1 : R⟦X⟧) = 0 := by
  apply PowerSeries.ext
  intro i
  simp [shift,coeff_mk]

lemma shift_sub (x y : R⟦X⟧) : shift (x-y) = shift x - shift y := by
  apply PowerSeries.ext
  intro i
  simp [shift,coeff_mk]

lemma shift_sub_iter (x y : R⟦X⟧) (n : ℕ) :
    (shift^[n]) (x-y) = (shift^[n]) x - (shift^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,shift_sub,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma shift_monomial (f : R⟦X⟧) : shift (X*f) = f := by
  simpa using shift_add (0 : R⟦X⟧) f

lemma shift_power (n : ℕ) :
    (shift^[n]) (((1-X):R⟦X⟧)^n) = (-1)^n ∧
    (shift^[n+1]) (((1-X):R⟦X⟧)^n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : ((1-X):R⟦X⟧)^(n+1) = (1-X)^n-X*(1-X)^n := by
      rw [pow_succ',sub_mul,one_mul]
    have hu : (shift^[n+1]) (((1-X):R⟦X⟧)^(n+1)) = (-1)^(n+1) := by
      rw [eq,shift_sub_iter,ih.2,Function.iterate_succ_apply,shift_monomial,ih.1,pow_succ]
      ring
    refine ⟨hu,?_⟩
    rw [Function.iterate_succ_apply',hu,pow_succ,mul_neg_one,← zero_sub,
        shift_sub,shift_zero,← ih.1,← Function.iterate_succ_apply' (shift (R := R)) n,ih.2,sub_zero]

/-- First row and consecutive differences of the normalized seed after
    applying the backward shift. Only the first b entries are used. -/
def seedRows (R : Type*) [CommRing R] : Rows R :=
  fun i => if i = 0 then -1 else shift ((1-X)^(i+1))

lemma seed_diag (a : ℕ) : IsUnit (col (seedRows R) a a) := by
  cases a with
  | zero => simp [col,seedRows]
  | succ n =>
    simp only [col,seedRows, Nat.succ_ne_zero, if_false]
    rw [← Function.iterate_succ_apply,(shift_power _).1]
    exact isUnit_one.neg.pow _

lemma seed_vanish (a i : ℕ) (h : a < i) : col (seedRows R) i a = 0 := by
  have first : col (seedRows R) (a+1) a = 0 := by
    cases a with
    | zero =>
      change shift (-1 : R⟦X⟧) = 0
      rw [← zero_sub,shift_sub,shift_one,shift_zero,sub_zero]
    | succ n =>
      simp only [col,seedRows, Nat.succ_ne_zero, if_false]
      rw [← Function.iterate_succ_apply,(shift_power _).2]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => exact first
  | succ j ih => rw [← Nat.add_assoc,col_step,ih,shift_zero]

theorem from_separator (P : Rows R → Prop) (hw : P (seedRows R))
    (hδ : ∀ v, P v → P (fun a => shift (v a)))
    (hm : ∀ f : R⟦X⟧, constantCoeff f = 1 → ∀ v, P v → P (fun a => f * v a))
    (n : ℕ) (Q : Rows R) :
    ∃ v, P v ∧ ∀ a < n, v a = Q a :=
  prescribe P (seedRows R) hw hδ hm seed_diag seed_vanish n Q

end
end ModularCuts
#print axioms ModularCuts.from_separator
