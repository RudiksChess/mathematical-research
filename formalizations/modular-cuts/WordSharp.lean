import WordZero

/-! Improved finite threshold. At prefix order two the leading hare
coefficient cannot be one because the tortoise order is one. This saves
four in the terminal bound. Oddness saves one more for prime endpoints. -/

namespace WordSharp
open GapSearch WordOrders WordUpper WordSpectrum

variable {K h : Nat} {w u : Word}

theorem prefix_order (p : Prefix K h w u) (hk : 2 ≤ K) (hh : 0 < h)
    (large : h < 2*K+4) : First 3 u 3 ∧ cuts 3 u 3 = h := by
  have hs := p.hare
  have hl := p.size
  have e0 : 0 < cuts 3 u 0 → 2*u.length ≤ 3*cuts 3 u 1 + 2 :=
    refinement u p.ne p.bounded 0
  have e1 : 0 < cuts 3 u 1 → 2*u.length ≤ 3*cuts 3 u 2 + 4 :=
    refinement u p.ne p.bounded 1
  have e2 : 0 < cuts 3 u 2 → 2*u.length ≤ 3*cuts 3 u 3 + 6 :=
    refinement u p.ne p.bounded 2
  have h0 : cuts 3 u 0 = 0 := by
    by_contra! he
    specialize e0 (Nat.pos_of_ne_zero he)
    omega
  have h1 : cuts 3 u 1 = 0 := by
    by_contra! he
    specialize e1 (Nat.pos_of_ne_zero he)
    omega
  have h2 : cuts 3 u 2 = 0 := by
    by_contra! he
    have ho : First 3 u 2 := by
      refine ⟨Nat.pos_of_ne_zero he,?_⟩
      intro j hj
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> assumption
    have hh' := WordPrime.order_bound u p.ne p.bounded p.tortoise_first ho
    have hne : cuts 3 u 2 ≠ 1 := by
      intro hlow
      rw [hlow,GapSchedule.factors.one] at hh'
      omega
    specialize e2 ho.1
    omega
  refine ⟨⟨by omega,?_⟩,by omega⟩
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> assumption

theorem prime_lower (hp : Nat.Prime h) (hw : w ∈ pool K h) : 2*K+5 ≤ h := by
  have hk : 2 ≤ K := by
    by_contra! he
    have e := (mem_pool K h w).mp hw
    rcases (show K=0 ∨ K=1 by omega) with rfl|rfl
    · have ew : w=[] := List.length_eq_zero_iff.mp e.1.1
      have hf := e.2.2.2
      rw [ew,show fertility 3 [] = 1 by rfl] at hf
      have := hp.two_le
      omega
    · obtain ⟨v,hw',hv⟩ := positive_hare (x:=0)
        (fun a ha => by have := e.1.2 a ha; omega) (e.2.1 0 (by omega))
        (by rw [e.2.2.2];exact hp.pos)
      have hv' : v=[] := by
        have hh := e.1.1
        rw [hw',List.length_append] at hh
        simp at hh
        exact hh
      have hf := e.2.2.2
      rw [hw',hv',show fertility 3 ([] ++ [0,0,0]) = 1 by decide] at hf
      have := hp.two_le
      omega
  have he : 2*K+4 ≤ h := by
    by_contra! hlo
    obtain ⟨u,p⟩ := prefix_exists hk hp.pos hw
    obtain ⟨ho,hv⟩ := prefix_order p hk hp.pos hlo
    have hr := WordPrime.order_bound u p.ne p.bounded p.tortoise_first ho
    rw [hv,Ω,Nat.primeFactorsList_prime hp,List.length_singleton] at hr
    omega
  have := hp.eq_two_or_odd
  omega

theorem prime_empty (hp : Nat.Prime h) (large : h < 2*K+5) :
    pool K h = ∅ ∧ A K h = 0 := by
  have e : pool K h = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun w hw => Nat.not_le_of_gt large (prime_lower hp hw)
  exact ⟨e,by simp [A,e]⟩

theorem zero_middle (hk : 2 ≤ K) (hh : 0 < h) (large : h < 2*K+4)
    (hz : optimum h=0) (hw : w ∈ pool K h) : fertility 2 w = 0 := by
  obtain ⟨u,p⟩ := prefix_exists hk hh hw
  obtain ⟨ho,he⟩ := prefix_order p hk hh large
  obtain ⟨m,hmu,_⟩ := first_exists 2 _ p.ne
  have ht : 3 ≤ m := by
    by_contra! hm
    have h0 := WordZero.deficit u p.ne p.bounded p.tortoise_first ho hmu p.tortoise_lead hm
    rw [he] at h0
    have := h0.positive hh
    omega
  rw [p.middle,EndpointUpper.slots3,hmu.2 0 (by omega),hmu.2 1 (by omega),
    hmu.2 2 (by omega)]

end WordSharp
#print axioms WordSharp.prefix_order
#print axioms WordSharp.prime_lower
#print axioms WordSharp.prime_empty
#print axioms WordSharp.zero_middle
