import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# The two-pair series identity

This proof treats the repeated-maximum formulas as definitions and verifies
the algebraic right inverse for all four modes over any commutative ring.
The permutation parity and length requirements, combinatorial identities,
final lifts and necessity of the label counts are separate written arguments.

Rudik Rompich's mathematical research project. Proof developed with OpenAI Codex.
-/

open PowerSeries

namespace ModularCuts.TwoPairs
noncomputable section

variable {R : Type*} [CommRing R]

def δ (f : R⟦X⟧) : R⟦X⟧ := mk fun n => coeff (n+1) f
def L (z f : R⟦X⟧) := z * δ f
def Txx (z a : R⟦X⟧) := z^2 * δ a
def Hxx (z a : R⟦X⟧) := z * δ (δ a) + X*z^2 * δ a

theorem δX (f : R⟦X⟧) : δ (X*f) = f := by
  ext n
  simp [δ, coeff_mk, coeff_succ_X_mul]

theorem Xδ (f : R⟦X⟧) (h : constantCoeff f = 1) : X*δ f = f-1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,h]
  | succ n => simp [δ, coeff_mk, coeff_succ_X_mul, coeff_one]

theorem lifted (z f : R⟦X⟧) (hz : z*(1-X)=1) :
    L z (z*(1+X*f)) = z^2*(1+f) := by
  have he : z*(1+X*f) = 1+X*(z*(1+f)) := by
    calc
      _ = z*(1-X)+X*(z*(1+f)) := by ring
      _ = _ := by rw [hz]
  rw [he, L, pow_two, mul_assoc]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [δ, coeff_mk, map_add, coeff_one, if_neg (by omega), coeff_succ_X_mul, zero_add]

theorem xx (z U V J C : R⟦X⟧) (hz : z*(1-X)=1) (hJ : constantCoeff J=1)
    (hJC : J*C=(1-X)*U) (hC : C=(1-X)^2*U-X^2*V) :
    Txx z (X*J)*C=z*U ∧ Hxx z (X*J)*C=z*(U+X*V) := by
  have h : z^2*(J*C) = z*U := by
    rw [hJC]
    calc
      _ = z * (z*(1-X))*U := by ring
      _ = _ := by rw [hz,mul_one]
  constructor
  · rw [Txx,δX,mul_assoc,h]
  · apply PowerSeries.X_mul_injective
    rw [Hxx,δX]
    calc
      _ = z*((X*δ J)*C)+X^2*(z^2*(J*C)) := by ring
      _ = z*(J*C-C)+X^2*(z*U) := by rw [Xδ J hJ,sub_mul,one_mul,h]
      _ = _ := by rw [hJC,hC]; ring

theorem inverse (f : R⟦X⟧) (hf : constantCoeff f=1) :
    ∃ g : R⟦X⟧, f*g=1 ∧ constantCoeff g=1 := by
  have hu : IsUnit f := by
    rw [isUnit_iff_constantCoeff,hf]
    exact isUnit_one
  obtain ⟨g,hg⟩ := hu.exists_right_inv
  exact ⟨g,hg,by simpa [hf] using congrArg (constantCoeff (R:=R)) hg⟩

theorem realizeXX (z P V : R⟦X⟧) (hz : z*(1-X)=1) :
    ∃ A C : R⟦X⟧, constantCoeff A=0 ∧ constantCoeff C=1 ∧
      Txx z A*C=z*(1+X*(X*P)) ∧ Hxx z A*C=z*(1+X*(V+X*P)) := by
  let U := 1+X*(X*P)
  let C := (1-X)^2*U-X^2*V
  have hc : constantCoeff C = 1 := by simp [C,U]
  obtain ⟨c,hc',hc₀⟩ := inverse C hc
  let J := (1-X)*U*c
  have hj : J*C=(1-X)*U := by rw [show J=(1-X)*U*c from rfl, mul_assoc, mul_comm c C, hc',mul_one]
  obtain ⟨ht,hh⟩ := xx z U V J C hz (by simp [J,U,hc₀]) hj rfl
  refine ⟨X*J,C,by simp,hc,ht,?_⟩
  rw [hh]
  unfold U
  ring

theorem modes (E O F G : R⟦X⟧)
    (hE : constantCoeff E=1) (hO : constantCoeff O=1) (hG : constantCoeff G=1) :
    ∃ B D W P V : R⟦X⟧, constantCoeff B=1 ∧ constantCoeff D=1 ∧
      B-1=X^2*W ∧ B*D=E ∧ P*B*D=O ∧ (1+V)*W*D=F ∧ P*W*D=G := by
  obtain ⟨e,he,_⟩ := inverse E hE
  obtain ⟨o,ho,ho₀⟩ := inverse O hO
  let P := O*e
  let Q := G*o
  let A := 1-X^2*Q
  have ha : constantCoeff A = 1 := by simp [A]
  obtain ⟨B,hb,hb₀⟩ := inverse A ha
  let D := E*A
  let W := B*Q
  have hd₀ : constantCoeff D=1 := by simp [D,hE,ha]
  have hw₀ : constantCoeff W=1 := by simp [W,Q,hb₀,hG,ho₀]
  obtain ⟨w,hw,_⟩ := inverse (W*D) (by simp [hw₀,hd₀])
  have hwd : B-1=X^2*W := by
    calc
      _ = B-A*B := by rw [hb]
      _ = _ := by unfold W A; ring
  have hbd : B*D=E := by
    calc
      _ = E*(A*B) := by unfold D; ring
      _ = E := by rw [hb,mul_one]
  have hp : P*B*D=O := by
    calc
      _ = O*(e*(B*D)) := by unfold P; ring
      _ = O := by rw [hbd,mul_comm e E,he,mul_one]
  refine ⟨B,D,W,P,F*w-1,hb₀,hd₀,hwd,hbd,hp,?_,?_⟩
  · calc
      _ = F*((W*D)*w) := by ring
      _ = F := by rw [hw,mul_one]
  · calc
      _ = G*((P*B*D)*o) := by unfold W Q; ring
      _ = G := by rw [hp,ho,mul_one]

theorem two_pairs (z E O F G : R⟦X⟧) (hz : z*(1-X)=1)
    (hE : constantCoeff E=1) (hO : constantCoeff O=1) (hG : constantCoeff G=1) :
    ∃ A B C D : R⟦X⟧,
      constantCoeff A=0 ∧ constantCoeff B=1 ∧ constantCoeff C=1 ∧ constantCoeff D=1 ∧
      L z (Txx z A*C)*B*D=z^2*(E+X*O) ∧
      L z (Hxx z A*C)*(B-1)*D=X^2*z^2*(F+X*G) := by
  obtain ⟨B,D,W,P,V,hb,hd,hw,he,ho,hf,hg⟩ := modes E O F G hE hO hG
  obtain ⟨A,C,ha,hc,ht,hh⟩ := realizeXX z P V hz
  refine ⟨A,B,C,D,ha,hb,hc,hd,?_,?_⟩
  · rw [ht,lifted _ _ hz]
    calc
      _ = z^2*(B*D+X*(P*B*D)) := by ring
      _ = _ := by rw [he,ho]
  · rw [hh,lifted _ _ hz,hw]
    calc
      _ = X^2*z^2*((1+V)*W*D + X*(P*W*D)) := by ring
      _ = _ := by rw [hf,hg]

end
end ModularCuts.TwoPairs

#print axioms ModularCuts.TwoPairs.two_pairs
