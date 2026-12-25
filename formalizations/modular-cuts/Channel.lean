import Universal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Separation of an arbitrary finite number of channels, over any commutative ring.
The predicate models realizability at every finite precision. Its two closure
properties and the seed are hypotheses. Row indices start at zero.
-/
open PowerSeries Finset
namespace ModularCuts
noncomputable section
variable {R : Type*} [CommRing R]
abbrev Rows (R : Type*) [CommRing R] := ℕ → R⟦X⟧

def col (W : Rows R) (n : ℕ) (a : ℕ) : R⟦X⟧ := (shift^[n]) (W a)

lemma col_step (W : Rows R) (n a : ℕ) : col W (n+1) a = shift (col W n a) := by
  simp [col, Function.iterate_succ_apply']

/-- After n shifts, all lower columns can be mixed into column n. -/
theorem mix (P : Rows R → Prop) (W : Rows R) (hW : P W)
    (hδ : ∀ v, P v → P (fun a => shift (v a)))
    (hm : ∀ f : R⟦X⟧, constantCoeff f = 1 → ∀ v, P v → P (fun a => f * v a))
    (n : ℕ) (A : Rows R) :
    P (fun a => col W n a + ∑ i ∈ range n, A i * col W i a) := by
  induction n generalizing A with
  | zero => simpa [col] using hW
  | succ n ih =>
    let f : R⟦X⟧ := 1 + X * A n
    have hf : constantCoeff f = 1 := by simp [f]
    have hu : IsUnit f := by rw [isUnit_iff_constantCoeff,hf]; exact isUnit_one
    obtain ⟨g,hg⟩ := hu.exists_right_inv
    let B : Rows R := fun i => g * (X * A i)
    have eq : (fun a => col W (n+1) a + ∑ i ∈ range (n+1), A i * col W i a) =
        fun a => shift (f * (col W n a + ∑ i ∈ range n, B i * col W i a)) := by
      funext a
      have hs : f * (∑ i ∈ range n, B i * col W i a) =
          X * ∑ i ∈ range n, A i * col W i a := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        dsimp [B]
        rw [← mul_assoc, ← mul_assoc, hg, one_mul, mul_assoc]
      rw [col_step, mul_add, hs, sum_range_succ]
      rw [show f * col W n a + X * (∑ i ∈ range n, A i * col W i a) =
        col W n a + X * ((∑ i ∈ range n, A i * col W i a) + A n * col W n a)
        by unfold f; ring, shift_add]
    rw [eq]
    exact hδ _ (hm f hf _ (ih B))

theorem triangular (W : Rows R)
    (hd : ∀ a, IsUnit (col W a a))
    (hz : ∀ a i, a < i → col W i a = 0)
    (n : ℕ) (Q : Rows R) :
    ∃ A : Rows R, ∀ a < n, (∑ i ∈ range n, A i * col W i a) = Q a := by
  induction n with
  | zero => exact ⟨Q,by simp⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨g,hg⟩ := (hd n).exists_right_inv
    let d := Q n - ∑ i ∈ range n, B i * col W i n
    let A : Rows R := fun i => if i = n then d * g else B i
    refine ⟨A,?_⟩
    intro a ha
    have hs : (∑ i ∈ range n, A i * col W i a) =
        ∑ i ∈ range n, B i * col W i a := by
      apply sum_congr rfl
      intro i hi
      simp [A,ne_of_lt (mem_range.mp hi)]
    rw [sum_range_succ,hs]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h|h
    · rw [hz a n h,mul_zero,add_zero,hB a h]
    · subst a
      rw [show A n = d * g by simp [A],mul_assoc,mul_comm g,hg,mul_one]
      unfold d
      ring

theorem prescribe (P : Rows R → Prop) (W : Rows R) (hW : P W)
    (hδ : ∀ v, P v → P (fun a => shift (v a)))
    (hm : ∀ f : R⟦X⟧, constantCoeff f = 1 → ∀ v, P v → P (fun a => f * v a))
    (hd : ∀ a, IsUnit (col W a a))
    (hz : ∀ a i, a < i → col W i a = 0)
    (n : ℕ) (Q : Rows R) :
    ∃ v, P v ∧ ∀ a < n, v a = Q a := by
  obtain ⟨A,hA⟩ := triangular W hd hz n Q
  refine ⟨_,mix P W hW hδ hm n A,?_⟩
  intro a ha
  rw [hz a n ha,zero_add,hA a ha]

end
end ModularCuts
#print axioms ModularCuts.prescribe
