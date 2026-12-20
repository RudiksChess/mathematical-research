import Threshold
import Padding

/-!
# Rompich's branch theorem (working name)

The statement quantifies over the original list of units, with the unscaled
rational expression for each branch. No prime coverage hypothesis remains.
-/
namespace Branch

theorem rompich_branch_theorem (r c : ℕ) :
    ListUniversal r c ↔ (if c = 0 then 11 else if c ≤ 2 then 8 else 7) ≤ r :=
  (universal_iff_list r c).symm.trans (classification r c)

/-- The same statement expanded to expose the scope of the correction count
and the modulus, without any project definitions. -/
theorem expanded (r c : ℕ) :
    (∀ m : ℕ, 1 < m → m.Coprime 6 →
      ∀ H v : ZMod m, IsUnit H →
      ∃ j : ℕ, j ≤ c ∧ j ≤ r ∧ ∃ xs : List (ZMod m)ˣ,
        xs.length = r ∧ (↑xs.prod : ZMod m) = H ∧
        (xs.map (fun x : (ZMod m)ˣ => ((x : ZMod m)^2 + 2 - 3 * (↑(x⁻¹) : ZMod m)^2) *
           (48 : ZMod m)⁻¹)).sum + 2 * (j : ZMod m) = v) ↔
       (if c = 0 then 11 else if c ≤ 2 then 8 else 7) ≤ r :=
  rompich_branch_theorem r c

end Branch

/-- Exact threshold for prescribing the three polynomial coefficients,
including the choice of odd representatives and the padding parameter. -/
theorem Branch.raw_classification (r c : ℕ) :
    Branch.RawUniversal r c ↔ (if c = 0 then 11 else if c ≤ 2 then 8 else 7) ≤ r :=
  (Branch.universal_iff_raw r c).symm.trans (Branch.classification r c)
