import EndpointCount
import EndpointLower

/-!
# Fixed-endpoint classification, conditional on word certificates

The finite set S may be any one common endpoint class. For the lower bound
it must contain the parametric family. The upper bound holds for any S
whose members have upper traces. The scale n is the total length, and
R is a fixed comparison between n and the number k of odd choices per slot.
-/

namespace EndpointClassification
open GapSearch EndpointCount EndpointUpper EndpointLower

theorem growth {h L : ℕ} (hh : 0 < h) (hL : 0 < L) (hc : 0 < optimum h)
    (R s : ℕ) :
    ∃ C : ℕ, ∀ {n k : ℕ} {S : Finset ℕ}, 0 < n → n ≤ R*k →
      (∀ M ∈ S, Supports n L h M) → Family (optimum h - 1) k S →
      let d := 2*optimum h-1
      S.card ≤ factor L Ω h * n^d + 1 ∧ n^(d*s) ≤ C * S.card^s * n := by
  let r := optimum h - 1
  let d := 2 * optimum h - 1
  have hd : 2*r+1 = d := by unfold r d; omega
  obtain ⟨A,hA⟩ := Family.power_bound r s (factor L Ω h)
  refine ⟨R^(d*s)*A,?_⟩
  intro n k S hn hk hs fam
  refine ⟨positive_bound hh hn hL hs hc,?_⟩
  have hb : ∀ m ∈ S, m ≤ factor L Ω h * n^(2*r+1) := by
    intro m hm
    obtain ⟨gs,x,ℓ,a,b,c,xs,tr,hlen,hv,rfl⟩ := hs m hm
    rw [hd]
    exact (GapSchedule.upper_cases hh hn hL tr (terminal hn hlen a b c xs hv)).2 hc
  have he := hA hn fam hb
  rw [hd] at he
  apply (Nat.pow_le_pow_left hk (d*s)).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ he).trans
  exact le_of_eq (by ring)

end EndpointClassification
#print axioms EndpointClassification.growth
