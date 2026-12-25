import WordEvalFresh
import WordEvalShort
import WordEvalGap
import WordLowerIndependent

/-! Fixed hare endpoint and unit tortoise endpoint, on actual words.
The same constant L works at all sizes and all moment orders. -/
namespace WordOverall
open GapSearch WordUpper WordSpectrum WordEval WordNormalize EndpointUpper

variable {H : Nat}

theorem bounds (hh : 0 < H) :
    ∃ L : Nat, 0 < L ∧ ∀ n : Nat, 0 < n → Bounds H n L := by
  obtain ⟨B,hB,short⟩ := shortD hh
  refine ⟨2*B,by omega,?_⟩
  intro n hn
  obtain ⟨hs,hd⟩ := short n hn
  refine ⟨flat hn,?_,?_,?_,?_,?_,?_⟩
  · intro w h t d hl
    exact (hs d hl).trans (Nat.cast_le.mpr (by omega))
  · intro U x a h t v _ hu hu' ha ha' _
    exact fresh hn hu hu' ha ha'
  · intro A R x b h t v k d ha hb he hlo hi _ _
    exact WordEvalGap.full hn ha he hb hlo hi (d.bounded x) (fresh hn hb he hlo (by omega))
  · intro A R x b h t v k d ha hb he hlo hi hk hk' hp
    obtain ⟨hs',hb'⟩ := hd d ha hb he hlo hi hk hk'
    exact WordEvalGap.passive hn ha he hb hlo hi (d.bounded x) hs' hb' hp
  · intro A R x h t v k d ha hb he hk hk' _
    obtain ⟨hs',hb'⟩ := hd d ha hb he (by decide) (by decide) hk hk'
    exact WordEvalGap.active hn ha he hb (d.bounded x) hs' hb'
  · intro A x R h t v _ he hb
    exact forced n he hb

theorem upper (hh : 0 < H) :
    ∃ L : Nat, 0 < L ∧ ∀ K : Nat, 2 ≤ K → H < 2*K → Upper K H L := by
  obtain ⟨L,hL,hl⟩ := bounds hh
  exact ⟨L,hL,fun K hk he =>
    WordMass.upper hk hh he (estimates (by omega) (hl (3*K) (by omega)))⟩

theorem individual (hh : 0 < H) (ho : 0 < optimum H) :
    ∃ D : Nat, ∀ K : Nat, 2 ≤ K → H < 2*K → ∀ w ∈ pool K H,
      fertility 2 w ≤ D * (3*K)^(2*optimum H-1) := by
  obtain ⟨L,hL,hu⟩ := upper hh
  refine ⟨factor L Ω H,?_⟩
  intro K hk he w hw
  have hn : 0 < 3*K := by omega
  obtain ⟨gs,x,ℓ,a,b,c,xs,tr,hlen,hv,eq⟩ := hu K hk he w hw
  rw [eq]
  exact (GapSchedule.upper_cases hh hn hL tr (EndpointUpper.terminal hn hlen a b c xs hv)).2 ho

theorem growth (hh : 0 < H) (hc : 2 ≤ Ω H) (ho : 0 < optimum H) :
    ∃ L K₀ : Nat, 0 < L ∧ ∀ s : Nat, ∃ C : Nat, ∀ K : Nat, K₀ ≤ K →
      let d := 2*optimum H - 1
      A K H ≤ factor L Ω H * (3*K)^d + 1 ∧
        (3*K)^(d*s) ≤ C * (A K H)^s * (3*K) := by
  obtain ⟨L,hL,hl⟩ := bounds hh
  obtain ⟨K₀,h⟩ := WordMass.growth WordLower.all_local hh hc ho hL
    (fun K hk _ => ⟨_,estimates (by omega) (hl (3*K) (by omega))⟩)
  exact ⟨L,K₀,hL,h⟩

end WordOverall
#print axioms WordOverall.bounds
#print axioms WordOverall.upper
#print axioms WordOverall.individual
#print axioms WordOverall.growth
