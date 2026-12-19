import Quarter.Finite

/-! Prime and composite rows in the joint stack-sorting spectrum.
The same target realizes both counts, as in Joint.Realizes.
The finite and cofinite conclusions use no analytic prime estimate. -/
namespace Quarter

/-- Composite rows contain an explicit tail of the natural numbers. -/
theorem row_tail {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    ∃ r : ℕ, 2 ≤ r ∧ r < n ∧ Set.Ici (r + 4) ⊆ row n := by
  obtain ⟨r, ⟨s, he⟩, hr, hlt⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have hs : 2 ≤ s := by
    by_contra! h
    interval_cases s <;> simp_all
  refine ⟨r, hr, hlt, ?_⟩
  intro t ht
  rw [he]
  exact Joint.composite_row r s t hr hs ht

/-- Only finitely many counts are missing in a composite row. -/
theorem row_cofinite {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    ((row n)ᶜ).Finite := by
  obtain ⟨r, _, _, tail⟩ := row_tail hn hc
  apply (Set.finite_Iio (r + 4)).subset
  intro t ht
  exact Set.mem_Iio.mpr (lt_of_not_ge (fun h => ht (tail (Set.mem_Ici.mpr h))))

/-- The finite/cofinite classification for all indices at least two. -/
theorem row_finite_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (row n).Finite ↔ n.Prime := by
  refine ⟨fun hf => ?_, row_finite⟩
  by_contra hc
  have hu := hf.union (row_cofinite hn hc)
  rw [Set.union_compl_self] at hu
  exact Set.infinite_univ hu

end Quarter

open Fertility

/-- Check the public interpretation directly against the two forward maps. -/
theorem row_classification {n : ℕ} (hn : 2 ≤ n) :
    let J := {z : ℕ | ∃ w : Word,
      w ≠ [] ∧ (∀ x, w.count x = 0 ∨ w.count x = 2) ∧
      Counts (fun u => run Mode.hare u = w) n ∧
      Counts (fun u => run Mode.tortoise u = w) z}
    (J.Finite ↔ n.Prime) ∧ (¬ n.Prime → (Jᶜ).Finite) :=
  ⟨Quarter.row_finite_iff_prime hn, Quarter.row_cofinite hn⟩

#print axioms row_classification
#print axioms Quarter.row_tail
#print axioms Quarter.row_cofinite
#print axioms Quarter.row_finite_iff_prime
