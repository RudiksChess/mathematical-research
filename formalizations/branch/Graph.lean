import Core
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Branch
open scoped BigOperators
abbrev U (p : ℕ) := (ZMod p)ˣ
abbrev G (p : ℕ) := Additive (U p) × ZMod p
abbrev Aux (p : ℕ) := ZMod p × ZMod p

def graph {p : ℕ} (x : U p) : G p :=
  (Additive.ofMul x, valF (x : ZMod p) (↑(x⁻¹)))
def auxGraph {p : ℕ} (x : U p) : Aux p :=
  ((x : ZMod p)^2, (↑(x⁻¹) : ZMod p)^2)

def energy {X A : Type} [Fintype X] [Add A] [DecidableEq A] (f : X → A) : ℕ :=
  ∑ x : X, ∑ y : X, ∑ z : X, ∑ w : X, if f x + f y = f z + f w then 1 else 0

noncomputable def coeff {p : ℕ} [NeZero p] (χ : AddChar (G p) ℂ) : ℂ :=
  ∑ x : U p, χ (graph x)
end Branch
