import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# The one-pair identity for formal series

We factor every series of constant one as C L(z³ A). Both A and C have
constant one and vanish in odd degrees after any reduction to characteristic
two. The finite-length realization of the factors by permutations is a
separate written theorem.

Rudik Rompich's mathematical research project. Proof developed with OpenAI Codex.
-/

open PowerSeries

namespace ModularCuts.OnePair
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def EvenSeries (f : R⟦X⟧) := ∀ n : ℕ, n%2=1 → coeff n f = 0

theorem decompose (q : R⟦X⟧) :
    ∃ E O : R⟦X⟧, EvenSeries E ∧ EvenSeries O ∧ E + X*O = q ∧
      constantCoeff E = constantCoeff q := by
  let E : R⟦X⟧ := mk fun n => if n%2=0 then coeff n q else 0
  let O : R⟦X⟧ := mk fun n => if n%2=0 then coeff (n+1) q else 0
  refine ⟨E,O,?_,?_,?_,?_⟩
  · intro n hn
    simp [E, coeff_mk, hn]
  · intro n hn
    simp [O, coeff_mk, hn]
  · apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [E, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [map_add, coeff_succ_X_mul]
      by_cases h : n%2=0
      · simp [E,O,coeff_mk,h,show (n+1)%2=1 by omega]
      · simp [E,O,coeff_mk,h,show (n+1)%2=0 by omega]
  · simp [E, ← coeff_zero_eq_constantCoeff]

theorem EvenSeries.add {a b : R⟦X⟧} (ha : EvenSeries a) (hb : EvenSeries b) :
    EvenSeries (a+b) := by
  intro n hn
  rw [map_add, ha n hn, hb n hn, add_zero]

theorem EvenSeries.mul {a b : R⟦X⟧} (ha : EvenSeries a) (hb : EvenSeries b) :
    EvenSeries (a*b) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have ht := Finset.mem_antidiagonal.mp hp
  by_cases he : p.1%2=1
  · rw [ha _ he, zero_mul]
  · rw [hb _ (by omega), mul_zero]

theorem EvenSeries.divide {a b : R⟦X⟧} (ha : EvenSeries a) (hab : EvenSeries (a*b))
    (h₀ : constantCoeff a = 1) : EvenSeries b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h := hab n hn
    rw [coeff_mul, Finset.sum_eq_single (0,n)] at h
    · simpa [coeff_zero_eq_constantCoeff, h₀] using h
    · rintro ⟨i,j⟩ hp he
      have ht : i+j=n := Finset.mem_antidiagonal.mp hp
      have hi : i ≠ 0 := by
        intro hi
        apply he
        simp [hi, show j=n by omega]
      by_cases ho : i%2=1
      · exact mul_eq_zero_of_left (ha _ ho) _
      · exact mul_eq_zero_of_right _ (ih j (by omega) (by omega))
    · simp

theorem EvenSeries.reduce {a : R⟦X⟧} (ha : EvenSeries a) (φ : R →+* S) :
    EvenSeries (PowerSeries.map φ a) := by
  intro n hn
  rw [coeff_map, ha n hn, map_zero]

theorem even_one : EvenSeries (1 : R⟦X⟧) := by
  intro n hn
  rw [coeff_one, if_neg (by omega)]

theorem even_square : EvenSeries ((X : R⟦X⟧)^2) := by
  intro n hn
  rw [coeff_X_pow, if_neg (by omega)]

theorem even_weight (h₂ : (2:S)=0) : EvenSeries ((1-X : S⟦X⟧)^2) := by
  have h : (2 : S⟦X⟧) = 0 := by
    simpa using congrArg (C (R := S)) h₂
  rw [show (1-X : S⟦X⟧)^2 = 1+X^2-2*X by ring, h, zero_mul, sub_zero]
  exact even_one.add even_square

def lift (z g : R⟦X⟧) := z * mk fun n => coeff (n+1) g

theorem lifted (z B : R⟦X⟧) (hz : z*(1-X)=1) :
    lift z (z*(1+X^2*B)) = z^2*(1+X*B) := by
  have he : z*(1+X^2*B) = 1 + X*(z*(1+X*B)) := by
    calc
      _ = z*(1-X) + X*(z*(1+X*B)) := by ring
      _ = _ := by rw [hz]
  rw [he, lift, pow_two, mul_assoc]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, map_add, coeff_one, if_neg (by omega), coeff_succ_X_mul, zero_add]

theorem pair_identity (z E B : R⟦X⟧) (hz : z*(1-X)=1) :
    ((1-X)^2*E) * lift z (z^3*((1-X)^2*(1+X^2*B))) = E + X*(E*B) := by
  have h : z^3*((1-X)^2*(1+X^2*B)) = z*(1+X^2*B) := by
    calc
      _ = z*(z*(1-X))^2*(1+X^2*B) := by ring
      _ = _ := by rw [hz, one_pow, mul_one]
  rw [h, lifted _ _ hz]
  calc
    _ = (z*(1-X))^2 * (E+X*(E*B)) := by ring
    _ = _ := by rw [hz, one_pow, one_mul]

theorem one_pair (z q : R⟦X⟧) (hz : z*(1-X)=1) (hq : constantCoeff q=1) :
    ∃ c a : R⟦X⟧, constantCoeff c=1 ∧ constantCoeff a=1 ∧
      c * lift z (z^3*a) = q ∧
      ∀ φ : R →+* S, (2:S)=0 →
        EvenSeries (PowerSeries.map φ c) ∧ EvenSeries (PowerSeries.map φ a) := by
  obtain ⟨E,O,hE,hO,he,h₀⟩ := decompose q
  have hu : IsUnit E := by
    rw [isUnit_iff_constantCoeff, h₀, hq]
    exact isUnit_one
  obtain ⟨V,hV⟩ := hu.exists_right_inv
  let B := V*O
  have hb : E*B=O := by rw [show B=V*O from rfl, ← mul_assoc, hV, one_mul]
  have hB : EvenSeries B := hE.divide (by rw [hb]; exact hO) (h₀.trans hq)
  refine ⟨(1-X)^2*E,(1-X)^2*(1+X^2*B),?_,?_,?_,?_⟩
  · simp [h₀,hq]
  · simp
  · rw [pair_identity _ _ _ hz, hb, he]
  · intro φ h₂
    simp only [map_mul, map_pow, map_sub, map_one, map_X, map_add]
    exact ⟨(even_weight h₂).mul (hE.reduce φ),
      (even_weight h₂).mul (even_one.add (even_square.mul (hB.reduce φ)))⟩

end
end ModularCuts.OnePair

#print axioms ModularCuts.OnePair.one_pair
