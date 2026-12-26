import WordLowerLocal

/-! Conditional reduction to local word identities, with no assumed
global family, coefficient growth, or alphabet-size realization. -/
namespace WordLower
open GapSearch GapBudget GapSchedule WordSpectrum EndpointLower

private theorem first_product (xs : List Gap) :
    (xs.map Prod.fst).prod = product xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.prod_cons,ih,product]

namespace Plan
variable {h r k : ℕ} (p : Plan h r)

def combined (x : Box r k) := combine (raw p.primary.B x.1.val) (p.blocks x)

theorem combined_stage (law : Local) (x y : Box r k) :
    Stage (p.combined x) (p.combined y) (singles (p.first::p.rest)) r 1
      (product (p.first::p.rest))
      (beta p.primary.B * (oddParam x.1 + 2) * ∏ i, p.factor x i) := by
  let g (i : Fin r) := p.rest.get (i.cast p.size.symm)
  let piece (z : Box r k) (i : Fin r) :=
    modified (p.gaps i).B (z.2 i).1.val (z.2 i).2.val
  have hi : (List.finRange r).map g = p.rest := by
    rw [← List.ofFn_eq_map]
    exact (List.ofFn_congr p.size p.rest.get).symm.trans (List.ofFn_get p.rest)
  have hh := (law.raw_block p.primary x.1.val y.1.val).1
  have hm := law.combine_many (List.finRange r) (piece x) (piece y)
    (Prod.snd ∘ g) (Prod.fst ∘ g) (p.factor x) hh
    (fun i _ => law.modified_block (p.gaps i) _ _ _ _)
  rw [← List.map_map,← List.map_map,hi,List.length_finRange,zero_add,first_product,
    ← List.prod_toFinset _ (List.nodup_finRange r),List.toFinset_finRange] at hm
  unfold combined blocks
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  exact hm

theorem all_stage (law : Local) (x y : Box r k) :
    let joined := fun z : Box r k =>
      combine (raw p.primary.B z.1.val) (p.blocks z ++ p.ps.map passive)
    Stage (joined x) (joined y) (singles (p.first::p.rest)) (r+p.ps.length) 1 h
      (p.value x) := by
  have ht := law.combine_many p.ps passive passive (fun _ => 0) id id
    (p.combined_stage law x y) (fun q hq => law.passive_block _ (p.primes q hq))
  rw [List.sum_map_zero,add_zero,List.map_id,p.total] at ht
  simp only [combined,combine,List.foldl_append,value] at ht ⊢
  exact ht

theorem ready (law : Local) (x y : Box r k) :
    Ready (p.core x) (p.core y) h (p.value x) := by
  have hst := p.all_stage law x y
  have he := p.balance
  unfold Ready core
  apply law.reduce_double
  apply law.reduce_single
  rw [zero_add,show 1 + p.doubles + singles (p.first :: p.rest) = r+p.ps.length by omega]
  exact hst

theorem realized (law : Local) {K : ℕ} (hk : p.overhead + (4*r+2)*k ≤ K)
    (x y : Box r k) :
    fertility 1 (p.word K x) = 1 ∧ fertility 2 (p.word K x) = p.value x ∧
      fertility 3 (p.word K x) = h ∧ Same (p.word K x) (p.word K y) :=
  law.finish_eq (p.ready law x y) K ((p.core_size x).trans hk) ((p.core_size y).trans hk)

theorem family_exists (law : Local) (K : ℕ) (hK : p.overhead + (4*r+2) ≤ K) :
    ∃ (k : ℕ) (w : Word), 0 < k ∧ 3*K ≤ (3*(p.overhead+2*(4*r+2)))*k ∧
      w ∈ pool K h ∧ Nonempty (Family r k (values K h w)) := by
  obtain ⟨k,hk,ha,hb⟩ := p.scale K hK
  let j : Fin k := ⟨0,hk⟩
  let z : Box r k := (j,fun _ => (j,j))
  have he := p.realized law ha
  refine ⟨k,p.word K z,hk,hb,p.word_mem ha z (he z z).1 (he z z).2.2.1,?_⟩
  exact ⟨p.family ha z (fun x => (he x x).1) (fun x => (he x x).2.2.1)
    (fun x => (he x x).2.1) (fun x => (he z x).2.2.2)⟩
end Plan

/-- The threshold is chosen before the exponent-loss parameter. -/
theorem growth (law : Local) {h L : ℕ} (hh : 0 < h) (hc : 2 ≤ Ω h)
    (ho : 0 < optimum h) (hl : 0 < L) :
    ∃ K₀ : ℕ, ∀ s : ℕ, ∃ C : ℕ, ∀ K : ℕ, K₀ ≤ K → Upper K h L →
      let d := 2*optimum h - 1
      A K h ≤ EndpointUpper.factor L Ω h * (3*K)^d + 1 ∧
        (3*K)^(d*s) ≤ C * (A K h)^s * (3*K) := by
  obtain ⟨p⟩ := plan hh hc ho
  let r := optimum h - 1
  refine ⟨p.overhead + (4*r+2),?_⟩
  intro s
  obtain ⟨C,hC⟩ := WordSpectrum.growth hh hl ho (3*(p.overhead+2*(4*r+2))) s
  refine ⟨C,?_⟩
  intro K hK hu
  obtain ⟨k,w,_,hb,hw,⟨fam⟩⟩ := p.family_exists law K hK
  exact hC (by omega) hb hu hw fam

end WordLower
#print axioms WordLower.Plan.ready
#print axioms WordLower.Plan.family_exists
#print axioms WordLower.growth
