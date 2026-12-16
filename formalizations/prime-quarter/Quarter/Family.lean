import Quarter.Words
import Quarter.Lower

/-! The finite lower bound for actual double-occurrence words. -/
namespace Quarter
open Lower

/-- For any admissible auxiliary prime set, count distinct large entries in
a row. Choices may repeat, and no primality assumption on the row is needed. -/
theorem realized_family {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a : ι → ℕ) (ha : ∀ i, (a i).Prime ∧ 11 ≤ a i)
    {n : ℕ} {Y Z : ℝ} (hn : n ≡ residue a [MOD modulus a])
    (hscale : 8 * modulus a * (Fintype.card ι : ℝ) * Y = n)
    (hZY : Z ≤ Y) (hay : ∀ i, (a i : ℝ) ≤ Z)
    (B : Finset ℕ) (hB : ∀ q ∈ B, q.Prime ∧ Z ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Y) :
    ∃ S : Finset ℕ, B.card ^ Fintype.card ι ≤ S.card * (Fintype.card ι).factorial ∧
      ∀ z ∈ S, Z ^ Fintype.card ι ≤ (z : ℝ) ∧ Joint.Realizes n z := by
  obtain ⟨S,hS,h⟩ := many_between a ha hn hscale hZY hay B hB
  refine ⟨S,hS,?_⟩
  intro z hz
  obtain ⟨hs,k,c,hc,en,ez⟩ := h z hz
  refine ⟨hs,?_⟩
  rw [en,ez]
  apply Words.encode a k c hc
  · intro i
    exact le_trans (by decide : 9 ≤ 11) (ha i).2
  · intro i
    obtain ⟨p,e⟩ := ha i
    exact p.eq_two_or_odd.resolve_left (by omega)

end Quarter
