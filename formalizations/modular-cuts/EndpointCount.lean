import GapSchedule
import EndpointTerminal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace EndpointCount
open GapBudget GapSearch GapSchedule EndpointUpper

def Supports (n L h M : Nat) : Prop :=
  ∃ (gs : List Gap) (x : W) (ℓ a b c : Nat) (xs : List Nat),
    Trace Retained n L h 1 3 gs x ∧ ℓ ≤ n ∧ Normalized n ℓ (a::b::c::xs) x ∧
    M = slots3 a b c

variable {n L h : Nat} {s : Finset Nat}

theorem prime_empty (hp : Nat.Prime h) (hs : ∀ M ∈ s, Supports n L h M) :
    s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro M hM
  obtain ⟨_,_,_,_,_,_,_,tr,_⟩ := hs M hM
  exact prime_exclusion hp tr

theorem zero_singleton (hh : 0 < h) (hn : 0 < n) (hL : 0 < L)
    (hs : ∀ M ∈ s, Supports n L h M) (he : s.Nonempty)
    (hc : optimum h = 0) (ht : factor L Ω h < n) : s = {0} := by
  have h0 : ∀ M ∈ s, M = 0 := by
    intro M hM
    obtain ⟨gs,x,ℓ,a,b,c,xs,tr,hlen,hv,rfl⟩ := hs M hM
    exact (upper_cases hh hn hL tr (terminal hn hlen a b c xs hv)).1 hc ht
  obtain ⟨k,hk⟩ := he
  ext m
  rw [Finset.mem_singleton]
  exact ⟨h0 m, fun e => (show k = m from (h0 k hk).trans e.symm) ▸ hk⟩

theorem positive_bound (hh : 0 < h) (hn : 0 < n) (hL : 0 < L)
    (hs : ∀ M ∈ s, Supports n L h M) (hc : 0 < optimum h) :
    s.card ≤ factor L Ω h * n^(2*optimum h-1) + 1 := by
  rw [← Finset.card_range (factor L Ω h * n^(2*optimum h-1) + 1)]
  apply Finset.card_le_card
  intro M hM
  obtain ⟨gs,x,ℓ,a,b,c,xs,tr,hlen,hv,rfl⟩ := hs M hM
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((upper_cases hh hn hL tr (terminal hn hlen a b c xs hv)).2 hc))

end EndpointCount
#print axioms EndpointCount.prime_empty
#print axioms EndpointCount.zero_singleton
#print axioms EndpointCount.positive_bound
