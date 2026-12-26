import WordLowerGrowth

/-! The passive-only construction. The first passive block has zero
constant term in the middle channel, so it serves as a first block
with designated middle coefficient zero. No extra local law is needed. -/
namespace WordLower
open GapSearch GapBudget WordSpectrum

def passiveCore (q : ℕ) (ps : List ℕ) :=
  reductions (combine (passive q) (ps.map passive)) (ps.length - 1)

theorem passiveReady (law : Local) (q : ℕ) (ps : List ℕ)
    (hq : Nat.Prime q) (hp : ∀ p ∈ ps, Nat.Prime p) (hl : 1 ≤ ps.length) :
    Ready (passiveCore q ps) (passiveCore q ps) (q * ps.prod) 0 := by
  have b := law.passive_block q hq
  have first : Stage (passive q) (passive q) 0 0 1 q 0 :=
    ⟨b.tortoise,b.hare,⟨b.middle.2 _ (by decide),by intro i hi; omega⟩,b.agreement⟩
  have all := law.combine_many ps passive passive (fun _ => 0) id id first
    (fun p h => law.passive_block p (hp p h))
  rw [List.sum_map_zero,List.map_id,zero_mul,zero_add,zero_add] at all
  unfold Ready passiveCore
  apply law.reduce_double
  rw [show 1+(ps.length-1) = ps.length by omega]
  exact all

/-- Every composite endpoint has words at every sufficiently large size,
including one with middle fertility zero. -/
theorem passive_exists (law : Local) {h : ℕ} (hh : 0 < h) (hc : 2 ≤ Ω h) :
    ∃ K₀, ∀ K : ℕ, K₀ ≤ K → ∃ w ∈ pool K h, fertility 2 w = 0 := by
  have he := Nat.prod_primeFactorsList hh.ne'
  have hp : ∀ p ∈ h.primeFactorsList, Nat.Prime p :=
    fun _ hv => Nat.prime_of_mem_primeFactorsList hv
  unfold Ω at hc
  cases hs : h.primeFactorsList with
  | nil => simp [hs] at hc
  | cons q ps =>
    rw [hs,List.length_cons] at hc
    rw [hs,List.prod_cons] at he
    rw [hs] at hp
    have hr := passiveReady law q ps (hp _ (List.mem_cons_self ..))
      (fun p hv => hp p (List.mem_cons_of_mem _ hv)) (by omega)
    rw [he] at hr
    refine ⟨(passiveCore q ps).n + 5,?_⟩
    intro K hk
    obtain ⟨ht,hm,hh',_⟩ := law.finish_eq hr K hk hk
    have hu := finish_uniform K _ hk
    exact ⟨_,(mem_pool _ _ _).mpr ⟨hu.1,hu.2,ht,hh'⟩,hm⟩

theorem zero (law : Local) {h L : ℕ} (hh : 0 < h) (hc : 2 ≤ Ω h)
    (hl : 0 < L) (ho : optimum h = 0) :
    ∃ K₀, ∀ K : ℕ, K₀ ≤ K → Upper K h L →
      A K h = 1 ∧ ∀ w ∈ pool K h, fertility 2 w = 0 := by
  obtain ⟨B,he⟩ := passive_exists law hh hc
  refine ⟨B + EndpointUpper.factor L Ω h + 1,?_⟩
  intro K hk hu
  obtain ⟨w,hw,_⟩ := he K (by omega)
  exact WordSpectrum.zero hh hl hu ho (by omega) ⟨w,hw⟩

end WordLower

#print axioms WordLower.passive_exists
#print axioms WordLower.zero
